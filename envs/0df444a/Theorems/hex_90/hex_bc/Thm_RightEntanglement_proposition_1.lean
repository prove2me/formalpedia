-- Prove2me | Theorems.hex_90.hex_bc.Thm_RightEntanglement_proposition_1
-- name    : RightEntanglement.proposition_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:36:44.640489+00:00
-- url     : https://prove2.me/theorems/90bc505a-2b8d-5ab8-b0f0-4ff27bd1383b
-- title:
--   Proposition 1 — the five-dimensional strategy (12)–(14) wins $G_{\mathrm{FMS}}$ with probability one
-- statement:
--   The state $|\psi\rangle$ of (12) and the measurements of Section 3.2 (Alice: $M^q_a$; Bob: the complex conjugates $\overline{N^r_b}$) form a strategy for $G_{\mathrm{FMS}}$ — $|\psi\rangle$ is a unit vector and every family is a POVM — and this strategy wins $G_{\mathrm{FMS}}$ with probability one.
--
--   Differences from the source:
--   - encoding: five answers per question of G_FMS, with question-dependent meaning → answer type `Fin 5` for both players with the fixed per-question labelling `decA`, `decB` (⊥ or a sign first, then the Magic-Square answers in a fixed order); reason: a relabelling of each question's five answers; the same game
--   - encoding: Alice measures in the basis |⊥⟩ plus a joint eigenbasis of row i (resp. of C₁ for the nonsign T_x answers), Bob uses complex conjugates of the column (resp. R₁) eigenvectors → Alice's effects are |⊥⟩⟨⊥| and the embedded rank-one joint spectral projections; Bob's effects are the entrywise conjugates of N^r_b; the bridge effects are |t^a_x⟩⟨t^a_x| and |u^b_y⟩⟨u^b_y| with the vectors (6), (13), (14); reason: the rank-one projections onto the basis vectors are the effects; the distinguished vectors are exactly those of (6)
--   - encoding: "the state and measurements above win" → the conjunction: ψ is a unit vector, every measurement is a POVM, and the winning probability is 1; reason: that the objects of Section 3.2 are a state and measurements is part of the claim
-- source:
--   L. Mančinska, The right entanglement for perfect nonlocality and zero-error communication, arXiv:2610.06512v1, Proposition 1, p. 10

import Definitions.hex_b0.hex_02.Def_RightEntanglement_FMS

namespace RightEntanglement

/-- Proposition 1, arXiv:2610.06512v1, p. 10. The state (12) and the measurements of Section 3.2
(Alice `M^q_a`, Bob the complex conjugates of `N^r_b`) form a strategy for `G_FMS`: `ψ` is a unit
vector, every measurement is a POVM, and it wins `G_FMS` with probability one. -/
theorem proposition_1 :
    IsUnitVec psiFMS ∧ (∀ q, IsPOVM (idealM q)) ∧ (∀ r, IsPOVM (fun b => conjEff (idealN r b))) ∧
      winProbOf gFMS psiFMS idealM (fun r b => conjEff (idealN r b)) = 1 := by sorry

end RightEntanglement
