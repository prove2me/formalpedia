-- Prove2me | Theorems.hex_6d.hex_28.Thm_RightEntanglement_corollary_8
-- name    : RightEntanglement.corollary_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:30.986505+00:00
-- url     : https://prove2.me/theorems/6d2851a4-45b7-55b5-92f4-e8268e066f7d
-- title:
--   Corollary 8 — a 50-input channel with $\alpha^*(\Gamma_{\mathrm{FMS}})=10$, $\alpha^*_{\mathrm{ME}}(\Gamma_{\mathrm{FMS}})\le9$, and a code using $|\chi_{\mathrm{FMS}}\rangle$
-- statement:
--   There is a classical channel $N_{\mathrm{FMS}}$ with $50$ inputs (the vertices of $\Gamma_{\mathrm{FMS}}=\Gamma_{G_{\mathrm{FMS}}}$) whose confusability graph is $\Gamma_{\mathrm{FMS}}$, and
--   $$\alpha^*(\Gamma_{\mathrm{FMS}})=10,\qquad\alpha^*_{\mathrm{ME}}(\Gamma_{\mathrm{FMS}})\le9.$$
--   An optimal code uses the state
--   $$|\chi_{\mathrm{FMS}}\rangle=\frac1{\sqrt{1+4\sqrt2}}\Big(|\perp,\perp\rangle+2^{1/4}\sum_{z\in\{0,1\}^2}|z,z\rangle\Big):\qquad(33)$$
--   there is a $10$-message zero-error code on $\Gamma_{\mathrm{FMS}}$ using $|\chi_{\mathrm{FMS}}\rangle$.
--
--   Differences from the source:
--   - encoding: five answers per question of G_FMS, with question-dependent meaning → answer type `Fin 5` for both players with the fixed per-question labelling `decA`, `decB` (⊥ or a sign first, then the Magic-Square answers in a fixed order); reason: a relabelling of each question's five answers; the same game
--   - reading: zero-error codes and α* ("the largest feasible M" in the operator characterization (8) of [CLMW10]) → codes are the operator conditions (8) (`IsCode`); α* and α*_ME are the suprema over ℕ of the feasible M, with ρ = I_n/n for α*_ME; reason: the paper defines α* through (8) (p. 8) and does not prove the [CLMW10] equivalence; the feasible sets are nonempty and bounded, so the suprema are maxima
--   - reading: "An optimal code uses the state |χ_FMS⟩" → a 10-message code (8) on Γ_FMS whose ρ is Bob's reduced state of χ_FMS exists; reason: 10 = α*(Γ_FMS), so such a code is optimal; this is the content of the sentence
--   - encoding: a 50-input classical channel N_FMS whose confusability graph is Γ_FMS → the vertex type (QA × Fin 5) ⊕ (QB × Fin 5) has 50 elements, and some finite channel on it has confusability graph `gameGraph gFMS`; reason: same claim
-- source:
--   L. Mančinska, The right entanglement for perfect nonlocality and zero-error communication, arXiv:2610.06512v1, Corollary 8, p. 16

import Definitions.hex_b0.hex_02.Def_RightEntanglement_FMS
import Definitions.hex_cd.hex_74.Def_RightEntanglement_ZeroError

namespace RightEntanglement

/-- Corollary 8 (Flagged Magic-Square channel), arXiv:2610.06512v1, p. 16. There is a 50-input
classical channel `N_FMS` whose confusability graph is `Γ_FMS = Γ_{G_FMS}`, with
`α*(Γ_FMS) = 10` and `α*_ME(Γ_FMS) ≤ 9`; and a 10-message (hence optimal) zero-error code uses the
state `|χ_FMS⟩ = (1 + 4√2)^{-1/2} (|⊥,⊥⟩ + 2^{1/4} ∑_{z ∈ {0,1}²} |z, z⟩)` (33). -/
theorem corollary_8 :
    Fintype.card (QA × Fin 5 ⊕ QB × Fin 5) = 50 ∧
      (∃ (O : Type) (_ : Fintype O) (N : Channel (QA × Fin 5 ⊕ QB × Fin 5) O),
        confusabilityGraph N = gameGraph gFMS) ∧
      alphaStar (gameGraph gFMS) = 10 ∧ alphaStarME (gameGraph gFMS) ≤ 9 ∧
      CodeUsing (gameGraph gFMS) 10 chiFMS := by sorry

end RightEntanglement
