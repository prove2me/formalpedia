-- Prove2me | Theorems.hex_99.hex_77.Thm_MultiQHT_proposition_C_1
-- name    : MultiQHT.proposition_C_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:05:10.924752+00:00
-- url     : https://prove2.me/theorems/9977e0ce-b128-5812-8f54-7e50237bbac6
-- title:
--   Proposition C.1 — Sylvester/integral, supremum and infimum representations of the harmonic mean $\mathrm{HM}_s(A,B)$
-- statement:
--   Let $A,B\ge0$ be trace class on a separable Hilbert space, $s\in(0,1)$, and $\mathrm{HM}_s(A,B)$ as in Definition 4.1 (computed in any complete orthonormal eigenbases $(u,a)$, $(v,b)$ of $A$, $B$).
--
--   (i) The Sylvester equation $sAW+(1-s)WB=AB$ has exactly one bounded solution with $W=A^0WB^0$. Every such $W$ is trace class, and
--   $$\mathrm{HM}_s(A,B)=\operatorname{Tr}[W]=\langle A,(s\mathcal L_A+(1-s)\mathcal R_B)^{-1}(B)\rangle=\int_0^\infty\operatorname{Tr}[A\,e^{-tsA}B\,e^{-t(1-s)B}]\,dt,$$
--   where the integrand is integrable on $(0,\infty)$.
--
--   (ii) $\mathrm{HM}_s(A,B)=\sup_{Y=A^0YB^0}\{\operatorname{Tr}[Y+Y^\dagger]-(1-s)\operatorname{Tr}[Y^\dagger A^{-1}Y]-s\operatorname{Tr}[YB^{-1}Y^\dagger]\}$, with pseudo-inverses.
--
--   (iii) $\mathrm{HM}_s(A,B)=\inf_X\{\frac1{1-s}\operatorname{Tr}[(\mathbf1-X)^\dagger A(\mathbf1-X)]+\frac1s\operatorname{Tr}[XBX^\dagger]\}$.
--
--   Differences from the source:
--   - encoding: trace-class operators and Tr on a separable Hilbert space; Tr of a real quantity → published IsModulusTraceClass and basisOperatorTrace (scalar field ℂ); real quantities as the real part of the trace; reason: the basis trace is the trace on trace-class operators and is basis independent; every trace compared is real; same instances
--   - encoding: spectral decompositions A = Σ a_i|u_i⟩⟨u_i|, B = Σ b_j|v_j⟩⟨v_j| defining the Nussbaum–Szkoła distributions (Definition 2.1) → arbitrary complete orthonormal eigenbases (HilbertBasis u, eigenvalues a with A u_i = a_i u_i, zero eigenvalues included), the statement holding for every choice; reason: every Nussbaum–Szkoła quantity used is independent of the choice of eigenbasis, and such eigenbases exist for positive trace-class operators; the paper quantifies over any decomposition
--   - reading: (i) "Let W be the solution of the Sylvester equation … satisfying W = A⁰WB⁰. Then HM_s(A,B) = Tr[W]" → existence and uniqueness of a bounded W with sAW + (1−s)WB = AB and W = A⁰WB⁰, and for every such W: W trace class and Tr W = HM_s(A,B); reason: "the solution" asserts existence and uniqueness; Tr W requires W trace class, which the integral representation gives
--   - reading: ⟨A, (sL_A + (1−s)R_B)⁻¹(B)⟩ → Σ_{i,j} a_i z_ij conj⟨u_i|v_j⟩ with z_ij = b_j⟨u_i|v_j⟩/(s a_i + (1−s) b_j) (0 when the denominator is 0); reason: M_s is diagonal on the rank-one operators |u_i⟩⟨v_j| (p. 24) and (·)⁻¹ is its pseudo-inverse; in infinite dimension the image of B need not be Hilbert–Schmidt, so the pairing is defined by its coefficient expansion
--   - encoding: ∫_0^∞ Tr[A e^{−tsA} B e^{−t(1−s)B}] dt → IntegrableOn on Set.Ioi 0 and the Bochner integral of the complex trace, with e^X = NormedSpace.exp X; reason: states that the integral converges and has the value HM_s(A,B); same content
--   - encoding: (ii) supremum over Y = A⁰YB⁰ of an objective with the pseudo-inverse traces Tr[Y†A⁻¹Y], Tr[YB⁻¹Y†] → sSup in EReal over bounded Y with Y = A⁰YB⁰, the quadratic terms computed in the eigenbases with values in [0, ∞]; reason: an infinite quadratic term gives −∞; a finite one forces Y trace class (Y = A^{1/2}·(A^{−1/2}Y)), so the supremum over bounded Y equals the one over trace-class Y; same value
--   - encoding: (iii) inf_X → IsGLB of the set of real objective values over bounded X; reason: the objective is finite for bounded X; IsGLB is the infimum without a junk value
-- source:
--   arXiv:2606.06246v1, Proposition C.1, p. 23

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02
import Definitions.hex_10.hex_74.Def_QChernoff_Trace_Power
import Definitions.hex_cf.hex_ef.Def_MultiQHT_Operators

open QAlgorithms.Papers.Independent.Next46.P02 QChernoff.Trace MeasureTheory
open scoped ENNReal

/-!
Proposition C.1 of H.-C. Cheng and P.-C. Liu, arXiv:2606.06246v1, p. 23: equivalent
representations of the Petz–Nussbaum–Szkoła harmonic mean `HM_s(A, B)` (Definition 4.1) for
positive semidefinite trace-class `A, B` and `s ∈ (0, 1)`.

`(u, a)` and `(v, b)` are arbitrary complete orthonormal eigenbases of `A` and `B`; `HM_s(A, B)`
is computed from them (it does not depend on the choice). Pseudo-inverse quadratic terms
`Tr[Y† A⁻¹ Y]`, `Tr[Y B⁻¹ Y†]` take values in `[0, ∞]`, so the objective of (201) is `EReal`-valued.
-/

namespace MultiQHT

/-- Proposition C.1. (i) The Sylvester equation `s A W + (1 − s) W B = A B` has a unique bounded
solution with `W = A⁰ W B⁰`; it is trace class with `Tr W = HM_s(A, B)`; the pairing
`⟨A, (s L_A + (1 − s) R_B)⁻¹(B)⟩` equals `HM_s(A, B)`; and
`HM_s(A, B) = ∫_0^∞ Tr[A e^{−tsA} B e^{−t(1−s)B}] dt` (integrable on `(0, ∞)`).
(ii) `HM_s(A, B) = sup_{Y = A⁰YB⁰} {Tr[Y + Y†] − (1 − s) Tr[Y†A⁻¹Y] − s Tr[Y B⁻¹ Y†]}`.
(iii) `HM_s(A, B) = inf_X {(1 − s)⁻¹ Tr[(1 − X)† A (1 − X)] + s⁻¹ Tr[X B X†]}`. -/
theorem proposition_C_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (A B : H →L[ℂ] H) (hA : 0 ≤ A) (hAtr : IsModulusTraceClass A)
    (hB : 0 ≤ B) (hBtr : IsModulusTraceClass B)
    {ι κ : Type*} (u : HilbertBasis ι ℂ H) (a : ι → ℝ) (hu : IsEigenbasis A u a)
    (v : HilbertBasis κ ℂ H) (b : κ → ℝ) (hv : IsEigenbasis B v b)
    (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    -- (i), first equality: the support-selected Sylvester solution `W` and `Tr W`
    ((∃! W : H →L[ℂ] H, IsSupportSylvester s A B W) ∧
      ∀ W : H →L[ℂ] H, IsSupportSylvester s A B W →
        IsModulusTraceClass W ∧ basisOperatorTrace W = (harmonicMean s a u b v : ℂ)) ∧
    -- (i), second equality: `⟨A, (s L_A + (1 − s) R_B)⁻¹(B)⟩`
    sylvesterPairing s a u b v = (harmonicMean s a u b v : ℂ) ∧
    -- (i), integral form
    (IntegrableOn (fun t : ℝ => basisOperatorTrace
        (A * NormedSpace.exp (-((t * s : ℝ) : ℂ) • A) * B *
          NormedSpace.exp (-((t * (1 - s) : ℝ) : ℂ) • B))) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), basisOperatorTrace
        (A * NormedSpace.exp (-((t * s : ℝ) : ℂ) • A) * B *
          NormedSpace.exp (-((t * (1 - s) : ℝ) : ℂ) • B)) = (harmonicMean s a u b v : ℂ)) ∧
    -- (ii), supremum representation (201)
    sSup {x : EReal | ∃ Y : H →L[ℂ] H, Y = supportProj A * Y * supportProj B ∧
        x = ((basisOperatorTrace (Y + star Y)).re : EReal)
          - ((1 - s : ℝ) : EReal) * ((quadLeftInv a u v Y : ℝ≥0∞) : EReal)
          - ((s : ℝ) : EReal) * ((quadRightInv u b v Y : ℝ≥0∞) : EReal)} =
      ((harmonicMean s a u b v : ℝ) : EReal) ∧
    -- (iii), infimum representation (202)
    IsGLB {x : ℝ | ∃ X : H →L[ℂ] H,
        x = 1 / (1 - s) * (basisOperatorTrace (star (1 - X) * A * (1 - X))).re
          + 1 / s * (basisOperatorTrace (X * B * star X)).re}
      (harmonicMean s a u b v) := by sorry

end MultiQHT
