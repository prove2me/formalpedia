-- Prove2me | Theorems.hex_b0.hex_14.Thm_DCPSim_section_III_C_xm
-- name    : DCPSim.section_III_C_xm
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:51.515487+00:00
-- url     : https://prove2.me/theorems/b014bd74-2ad5-5833-b4c7-0dcf2d21f08d
-- title:
--   Section III C, Eq. (3.13) — Theorem 1 for $X(m)$ measurements, $m\ne0$, via $C_m$; $m=0$ is deterministic (corrected: $q'\to q'_\mu$ as in Theorem 1)
-- statement:
--   (i) For $m\ne0$ and $a$ with $m_a=1$, $C_m=\prod_{j\ne a,m_j=1}\mathrm{CNOT}_{a\to j}$ satisfies $C_mX(m)C_m^\dagger=X_a$ and $(I+(-1)^\mu X(m))/2=C_m^\dagger((I+(-1)^\mu X_a)/2)C_m$ (3.13). $C_m$ and $C_m^\dagger$ map 3PP states to 3PP states, and on a 3PP state $\psi$ the measurement of $X(m)$ has the same compatibility and outcome probabilities as the measurement of $X_a$ on $C_m\psi$; applying $C_m^\dagger$ to the conditional state of the latter gives the conditional state of the former.
--   (ii) For $m\ne0$ the statement of Theorem 1 holds with $e_a$ replaced by $m$ and $\Delta_{e_a}q$ by $\Delta_mq$: compatibility iff $m\notin V$, or $m\in V$ and (2a), (2b) or (2c); with the same probabilities and post-measurement supports and phases.
--   (iii) For $m=0$ the operator is the identity and the outcome is deterministically $+1$ (probability 1, state unchanged) for every state.
--
--   Differences from the source:
--   - encoding: F_2^n, vectors of C^{2^n}, qubits 1, …, n → Bits n = Fin n → ZMod 2, vectors Bits n → ℂ (computational-basis amplitudes), qubits Fin n (from 0); reason: Lean convention; the same objects and instances
--   - encoding: C_m^† → star (cxChain m a), the conjugate transpose; reason: the adjoint of a matrix
--   - correction: cases (2b), (2c) write the updated phase as q′(x) → the phase polynomial q′_µ of outcome µ; reason: typo: the theorem's preamble introduces q′_µ depending on µ, and the formulas q − 2(−1)^µg, q + (4µ − d)h depend on µ (evidence: Theorem 1 preamble, PDF 6); no case is excluded
--   - correction: 'the same cases and update formulas apply' (with q′ for q′_µ in (2b), (2c) of Theorem 1) → the update formulas with q′_µ; reason: the same typo as in Theorem 1, PDF 7; no case excluded
--   - reading: 'affine function f : S → F_2' (2a), 'h : S → F_2' (2c) → f, h affine maps F_2^n → F_2, conditions imposed on S; reason: every affine function on an affine subspace extends to F_2^n, so the classes coincide
--   - reading: 'g : S → F_2 such that 2g is a third-order phase polynomial' (2b) → g : F_2^n → F_2 and a third-order phase polynomial p with p = 2g on S; reason: 2g is only defined on S; Corollary A.1 makes 'phase polynomial on S' independent of the extension
--   - reading: 'phase polynomial q′_µ : S′_µ → Z_8', 'the post-measurement state is defined by S′_µ, q′_µ' → the normalized post-measurement vector equals e^{iθ}|S′_µ|^{−1/2}Σ_{x∈S′_µ}ω_8^{q′_µ(x)}|x⟩; in case (1) a third-order q′_µ with the stated values exists; reason: the state depends only on q′_µ restricted to S′_µ; uniqueness of those values is immediate
--   - reading: case (2a) 'the post-measurement state is defined by S′_µ = S ∩ {f = µ}' for every µ → asserted for outcomes with Pr(µ) ≠ 0; reason: an outcome of probability 0 has no post-measurement state (the set S′_µ is empty)
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Section III C, X(m) measurements (Eq. (3.13)), p. 7

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_0e.hex_03.Def_DCPSim_PhasePoly
import Definitions.hex_65.hex_5c.Def_DCPSim_State3PP

namespace DCPSim

open Classical in
/-- arXiv:2610.06811v1, Section III C, Eq. (3.13), p. 7 (X(m) measurements).
(i) For `m ≠ 0` and `a` with `m_a = 1`, `C_m = ∏_{j ≠ a, m_j = 1} CNOT_{a→j}` satisfies
`C_m X(m) C_m^† = X_a` and `(I + (−1)^μ X(m))/2 = C_m^† ((I + (−1)^μ X_a)/2) C_m` (3.13); `C_m` and
`C_m^†` preserve 3PP states, and measuring `X(m)` on a 3PP state `ψ` has the same compatibility and
outcome probabilities as measuring `X_a` on `C_m ψ`, the conditional state being `C_m^†` applied to
the conditional state of the `X_a` measurement.
(ii) Consequently, for `m ≠ 0`, Theorem 1 holds with `e_a` replaced by `m` and `Δ_{e_a}q` by
`Δ_m q`: compatibility iff (1) `m ∉ V` or `m ∈ V` and (2a), (2b) or (2c), with the same
probabilities and post-measurement states.
(iii) For `m = 0` the operator is the identity and the outcome is deterministically `+1`. -/
theorem section_III_C_xm {n : ℕ} :
    (∀ (m : Bits n) (a : Fin n), m ≠ 0 → m a = 1 →
      cxChain m a * Xs m * star (cxChain m a) = Xq a ∧
      (∀ μ : ZMod 2, pauliProj (Xs m) μ = star (cxChain m a) * pauliProj (Xq a) μ * cxChain m a) ∧
      ∀ ψ : Bits n → ℂ, Is3PP ψ →
        Is3PP ((cxChain m a).mulVec ψ) ∧ Is3PP ((star (cxChain m a)).mulVec ψ) ∧
        (MeasCompatible (Xs m) ψ ↔ MeasCompatible (Xq a) ((cxChain m a).mulVec ψ)) ∧
        ∀ μ : ZMod 2, measProb (Xs m) μ ψ = measProb (Xq a) μ ((cxChain m a).mulVec ψ) ∧
          postState (Xs m) μ ψ =
            (star (cxChain m a)).mulVec (postState (Xq a) μ ((cxChain m a).mulVec ψ))) ∧
    (∀ m : Bits n, m ≠ 0 → ∀ (S : AffineSubspace (ZMod 2) (Bits n)),
      (S : Set (Bits n)).Nonempty → ∀ q : Bits n → ZMod 8, IsThirdOrderPP q →
      (MeasCompatible (Xs m) (ppVec (S : Set (Bits n)) q) ↔
        (m ∉ S.direction ∨
          (m ∈ S.direction ∧ (Case2aRep S q m ∨ Case2bRep S q m ∨
            Case2cRep S q m)))) ∧
      (m ∉ S.direction → ∀ μ : ZMod 2,
        measProb (Xs m) μ (ppVec (S : Set (Bits n)) q) = 1 / 2 ∧
        ∃ q' : Bits n → ZMod 8, IsThirdOrderPP q' ∧
          (∀ x ∈ S, q' x = q x ∧ q' (x + m) = q x + 4 * bitCast μ) ∧
          ∃ θ : ℝ, postState (Xs m) μ (ppVec (S : Set (Bits n)) q) =
            Complex.exp (θ * Complex.I) • ppVec {x | x ∈ S ∨ x + m ∈ S} q') ∧
      (m ∈ S.direction → ∀ f : Bits n → ZMod 2, IsAffineF2 f →
        (∀ x ∈ S, dderiv m q x = 4 * bitCast (f x)) → ∀ μ : ZMod 2,
        measProb (Xs m) μ (ppVec (S : Set (Bits n)) q) =
            (if ∀ x ∈ S, f x ≠ μ then 0 else if ∀ x ∈ S, f x = μ then 1 else 1 / 2) ∧
          (measProb (Xs m) μ (ppVec (S : Set (Bits n)) q) ≠ 0 →
            ∃ θ : ℝ, postState (Xs m) μ (ppVec (S : Set (Bits n)) q) =
              Complex.exp (θ * Complex.I) • ppVec {x | x ∈ S ∧ f x = μ} q)) ∧
      (m ∈ S.direction → ∀ g : Bits n → ZMod 2,
        (∃ p : Bits n → ZMod 8, IsThirdOrderPP p ∧ ∀ x ∈ S, p x = 2 * bitCast (g x)) →
        (∀ x ∈ S, dderiv m q x = 2 + 4 * bitCast (g x)) → ∀ μ : ZMod 2,
        measProb (Xs m) μ (ppVec (S : Set (Bits n)) q) = 1 / 2 ∧
          ∃ θ : ℝ, postState (Xs m) μ (ppVec (S : Set (Bits n)) q) =
            Complex.exp (θ * Complex.I) •
              ppVec (S : Set (Bits n)) (fun x => q x - 2 * (-1 : ZMod 8) ^ μ.val * bitCast (g x))) ∧
      (m ∈ S.direction → ∀ (h : Bits n → ZMod 2) (d : ZMod 8), IsAffineF2 h →
        (d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7) →
        (∀ x ∈ S, dderiv m q x = (-1 : ZMod 8) ^ (h x).val * d) → ∀ μ : ZMod 2,
        measProb (Xs m) μ (ppVec (S : Set (Bits n)) q) =
            (1 + (-1 : ℝ) ^ μ.val * Real.cos (d.val * Real.pi / 4)) / 2 ∧
          ∃ θ : ℝ, postState (Xs m) μ (ppVec (S : Set (Bits n)) q) =
            Complex.exp (θ * Complex.I) •
              ppVec (S : Set (Bits n)) (fun x => q x + (4 * bitCast μ - d) * bitCast (h x)))) ∧
    (∀ ψ : Bits n → ℂ, IsUnitVec ψ →
      Xs (0 : Bits n) = 1 ∧ measProb (Xs 0) 0 ψ = 1 ∧ measProb (Xs 0) 1 ψ = 0 ∧
        postState (Xs 0) 0 ψ = ψ) := by sorry

end DCPSim
