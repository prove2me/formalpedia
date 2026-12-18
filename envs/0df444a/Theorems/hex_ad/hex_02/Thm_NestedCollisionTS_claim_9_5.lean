-- Prove2me | Theorems.hex_ad.hex_02.Thm_NestedCollisionTS_claim_9_5
-- name    : NestedCollisionTS.claim_9_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:15:57.724796+00:00
-- url     : https://prove2.me/theorems/ad022341-0d84-500b-a9db-9554ebd6c8cd
-- title:
--   Claim 9.5 (proof of Theorem 9.3) — Pr[ℬ wins AvgFlipTest] equals the Figure 4 FlipTest probability of ℬ′
-- statement:
--   **Claim 9.5** (in the proof of Theorem 9.3, arXiv:2602.23763v3, p. 58). Fix $\{y_H\}$ and a non-uniform algorithm $\mathcal B$ with $H$-queries and $\mathsf{HaO}$ queries to $g$. Let $\mathcal B'$ be $\mathcal B$ with every $\mathsf{HaO}$ replaced by `Output`, and let $\rho_{st}$ on $XUWRD$ be the initialized mixed state. Then
--   $$\Pr[\mathcal B\text{ wins }\mathsf{AvgFlipTest}^{\{y_H\}}]=\mathbb E_{H,g}\Pr[\mathcal B\text{ wins }\mathsf{FlipTest}^{\{y_H\}}_{H,g}]=\big\|\Pi^{\mathcal B',\{y_H\}}_{\mathsf{FlipTest}}\big(\rho_{st}|0\rangle\langle0|_{A_1SB}\big)\Pi^{\mathcal B',\{y_H\}\dagger}_{\mathsf{FlipTest}}\big\|.$$
--
--   Lean: $\mathcal B'$ is a Section 8 algorithm (unitaries on $XUW\,A_1$, $\mathsf{PhO}$, `Output`) and $\mathcal B$ is the same steps with $\mathsf{HaO}$. The advice of $\mathcal B$ is $\rho_{H,g}\otimes|0\rangle\langle0|_{A_1}$, and $\rho_{st}$ is built from the same $\rho_{H,\hat r}$.
--
--   Differences from the source:
--   - reading: Y_H = "the set of ℓ-tuples with sum y_H" (Definition 9.2, Figure 10); Figure 4 step 5(b) requires "valid and has sum y_H" → Y_H = valid ℓ-tuples with H-sum y_H everywhere; reason: Claim 9.5 equates the two games, so one set must be used; valid tuples are the objects of Definition 6.1 and of Figure 4
--   - encoding: the middle term 𝔼_{H,g} Pr[ℬ wins FlipTest_{H,g}] → the definition of avgFlipTest; the statement equates its two ends; reason: AvgFlipTest runs FlipTest with uniformly chosen H, g (p. 58)
--   - encoding: the norm ‖Π ρ Π†‖ → the trace Tr(Π ρ Π†) (pFlipMixed); reason: Π ρ Π† is positive semidefinite, so its trace norm is its trace
--   - encoding: 𝒜' a unitary on XUWARD with PhO queries and Output operations (p. 38) → a list of unitaries on Q × A, PhO queries and Output operations, each reading x, u through a port into Q × A; Gen the Householder reflection mapping |0⟩ to the uniform superposition; reason: format of the registers; every quantity uses Gen only on |0⟩_S and through Gen† followed by Π_reset or a norm
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Claim 9.5 (proof of Theorem 9.3), p. 58

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_70.hex_c3.Def_NestedCollisionTS_Models
import Definitions.hex_cf.hex_84.Def_NestedCollisionTS_Compressed
import Definitions.hex_a9.hex_9a.Def_NestedCollisionTS_Advice
import Definitions.hex_64.hex_57.Def_NestedCollisionTS_Capacity

set_option autoImplicit false

open NestedCollisionTS

namespace NestedCollisionTS

/-- **Claim 9.5** (proof of Theorem 9.3, arXiv:2602.23763v3, p. 58). For arbitrary `{y_H}` and any
non-uniform algorithm `ℬ` with oracle queries to `H` and `HaO` queries to `g`, let `ℬ'` be the
algorithm obtained by substituting all `HaO` queries by `Output` operations, and let
`(ρ_st)_{XUWRD}` be the initialized mixed state (`ρ_{H,ĝ}` the advice of `ℬ` under `H`, `g`). Then
`Pr[ℬ wins AvgFlipTest^{y_H}] = 𝔼_{H,g} Pr[ℬ wins FlipTest^{y_H}_{H,g}] = ‖Π^{ℬ',{y_H}}_{FlipTest} (ρ_st |0⟩⟨0|_{A₁SB}) (Π^{ℬ',{y_H}}_{FlipTest})†‖`.

Here `ℬ'` is a Section 8 algorithm (`AdvAlg`: unitaries on `XUW A₁`, `PhO` queries, `Output`) and
`ℬ` the same steps with `HaO` (`AStep.toQStep`); `ℬ` plays Figure 10 on `XUW A₁` with advice
`ρ_{H,g} ⊗ |0⟩⟨0|_{A₁}`. The middle term is the definition of `AvgFlipTest` (`avgFlipTest`); the
right-hand side is the trace of the positive operator (its trace norm). -/
theorem claim_9_5 {Q : Type} [Fintype Q] [DecidableEq Q] {M l n : ℕ} [NeZero M]
    (B : AdvAlg Q M l n) (yH : DStd M n → Fin (2 ^ n))
    (adv : DStd M n → OutReg M l 1 → Matrix Q Q ℂ) (hadv : ∀ H r, IsDensity (adv H r)) :
    avgFlipTest yH (B.steps.map AStep.toQStep)
        (fun H g => Matrix.kronecker (adv H g) (proj (ket B.a0))) =
      pFlipMixed B yH (mixedAdvice B adv) := by sorry

end NestedCollisionTS
