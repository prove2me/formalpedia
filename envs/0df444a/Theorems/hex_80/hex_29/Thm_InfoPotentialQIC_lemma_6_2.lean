-- Prove2me | Theorems.hex_80.hex_29.Thm_InfoPotentialQIC_lemma_6_2
-- name    : InfoPotentialQIC.lemma_6_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:14.15636+00:00
-- url     : https://prove2.me/theorems/8029277d-0cba-51c5-9b51-b14a99411754
-- title:
--   Lemma 6.2 — small QIC lets local unitaries align the zero-input final states
-- statement:
--   Let $\Pi$ be a valid safe pure protocol with inputs in $\{0,1\}^2$, $I_0=\mathrm{QIC}(\Pi,\mu_0)$ and $|\psi_{xy}\rangle_{AB}$ its final workspace states (safe input registers written separately). Then $I(X:B\mid Y=0)\le3I_0$ and $I(Y:A\mid X=0)\le3I_0$. There are unitaries $U_A$ on $A$ and $U_B$ on $B$ such that $\theta=\psi_{00}$, $\eta=(I_A\otimes U_B)\psi_{01}$, $\zeta=(U_A\otimes I_B)\psi_{10}$, $\xi=(U_A\otimes U_B)\psi_{11}$ satisfy, with $\delta=\sqrt{6I_0}$,
--   $$\|\eta-\theta\|_2\le\delta,\quad\|\zeta-\theta\|_2\le\delta,\quad\|\eta-\zeta\|_2\le2\delta;$$
--   $\langle\theta|\eta\rangle$ and $\langle\theta|\zeta\rangle$ are real and nonnegative, $s_0:=\langle\eta|\theta\rangle\in[0,1]$ and $1-s_0=\tfrac12\|\eta-\theta\|_2^2\le3I_0$. Appending these input-controlled local unitaries (Alice applies $U_A$ iff $x=1$, Bob $U_B$ iff $y=1$) does not change the information potential: for every $p\in[0,1]$ the potential of the corrected final state under $\mu_p$ (reference $\alpha=\operatorname{diag}(2/3,1/3)$) equals that of the final state $\rho_r(p)$.
--
--   Differences from the source:
--   - encoding: safe protocol: input registers kept unchanged and used only as controls (Definition 2.7) → `SafeProtocol`: input-controlled isometries U_x (Alice), U_y (Bob) on the workspaces and a y-controlled final POVM; its QIC and its worst-case error are those of the pure protocol `toPure` (input registers adjoined, Σ_x |x⟩⟨x| ⊗ U_x); reason: a safe protocol is exactly a pure protocol whose isometries have this block form; same instances
--   - reading: log (base unspecified) in S, I, QIC (Definition 2.1) → log₂ (bits); reason: Lemma 6.1 (1 − F ≤ I(X:B)) is false in nats (orthogonal pure states give 1 > ln 2); all statements are consistent in bits, the paper's convention for qubit counts
--   - encoding: I(X : B | Y = 0), I(Y : A | X = 0) on τ^{µ₀} → mutual information of the classical–quantum states ½|0⟩⟨0| ⊗ ρ^{00}_B + ½|1⟩⟨1| ⊗ ρ^{10}_B and ½|0⟩⟨0| ⊗ ρ^{00}_A + ½|1⟩⟨1| ⊗ ρ^{01}_A; reason: conditioned on Y = 0 (resp. X = 0) the other input is uniform under µ₀ and the workspace state is ρ^{x0}_B (resp. ρ^{0y}_A)
--   - encoding: the appended local unitaries change neither QIC nor information potential → the potential clause is stated for the final cut and every p ∈ [0, 1]; QIC is not restated; reason: the unitaries are applied after the last message, so the message states Ψ^µ_i entering Definition 2.10 are unchanged by construction, and every earlier protocol state is unchanged
--   - encoding: the overlaps are real and nonnegative; s₀ ∈ [0, 1] → imaginary part 0 and real part ≥ 0 (and ≤ 1 for s₀); reason: same statement for complex numbers
-- source:
--   Yao and Zhou, Information Potential: A Variational Approach to Quantum Information Complexity, arXiv:2609.39328v2, Lemma 6.2, p. 19

import Mathlib
import Definitions.hex_57.hex_1e.Def_InfoPotentialQIC_AND

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC

/-- Yao and Zhou, arXiv:2609.39328v2, Lemma 6.2, p. 19. Let `Π` be a safe pure protocol,
`I₀ = QIC(Π, μ₀)`, `|ψ_xy⟩_AB` its final workspace states. Then `I(X : B | Y = 0) ≤ 3 I₀` and
`I(Y : A | X = 0) ≤ 3 I₀`; there are unitaries `U_A`, `U_B` such that `θ = ψ₀₀`,
`η = (I ⊗ U_B) ψ₀₁`, `ζ = (U_A ⊗ I) ψ₁₀`, `ξ = (U_A ⊗ U_B) ψ₁₁` satisfy, with `δ = √(6 I₀)`,
`‖η − θ‖ ≤ δ`, `‖ζ − θ‖ ≤ δ`, `‖η − ζ‖ ≤ 2δ`, the overlaps `⟨θ|η⟩`, `⟨θ|ζ⟩` are real and
nonnegative, `s₀ := ⟨η|θ⟩ ∈ [0, 1]` and `1 − s₀ = ½‖η − θ‖² ≤ 3 I₀`; and appending these
input-controlled local unitaries does not change the information potential (for every `p`, the
final potential under `μ_p` is unchanged). -/
theorem lemma_6_2 {O : Type} [Fintype O] (P : SafeProtocol Bool Bool O) (hP : P.IsValid) :
    (P.infoXB_Y0 ≤ 3 * P.QIC mu0 ∧ P.infoYA_X0 ≤ 3 * P.QIC mu0) ∧
    ∃ (UA : Matrix P.steps.finA P.steps.finA ℂ) (UB : Matrix P.steps.finB P.steps.finB ℂ),
      IsUnitaryMat UA ∧ IsUnitaryMat UB ∧
      vnorm (P.corrected UA UB false true - P.corrected UA UB false false) ≤
        Real.sqrt (6 * P.QIC mu0) ∧
      vnorm (P.corrected UA UB true false - P.corrected UA UB false false) ≤
        Real.sqrt (6 * P.QIC mu0) ∧
      vnorm (P.corrected UA UB false true - P.corrected UA UB true false) ≤
        2 * Real.sqrt (6 * P.QIC mu0) ∧
      (braket (P.corrected UA UB false false) (P.corrected UA UB false true)).im = 0 ∧
      0 ≤ (braket (P.corrected UA UB false false) (P.corrected UA UB false true)).re ∧
      (braket (P.corrected UA UB false false) (P.corrected UA UB true false)).im = 0 ∧
      0 ≤ (braket (P.corrected UA UB false false) (P.corrected UA UB true false)).re ∧
      (braket (P.corrected UA UB false true) (P.corrected UA UB false false)).im = 0 ∧
      0 ≤ (braket (P.corrected UA UB false true) (P.corrected UA UB false false)).re ∧
      (braket (P.corrected UA UB false true) (P.corrected UA UB false false)).re ≤ 1 ∧
      1 - (braket (P.corrected UA UB false true) (P.corrected UA UB false false)).re =
        1 / 2 * vnorm (P.corrected UA UB false true - P.corrected UA UB false false) ^ 2 ∧
      1 - (braket (P.corrected UA UB false true) (P.corrected UA UB false false)).re ≤
        3 * P.QIC mu0 ∧
      ∀ p ∈ Set.Icc (0 : ℝ) 1,
        infoPotential alphaAND (P.finalTKCorrected UA UB p) =
          P.potentialAt alphaAND (muP p) P.numMessages := by sorry

end InfoPotentialQIC
