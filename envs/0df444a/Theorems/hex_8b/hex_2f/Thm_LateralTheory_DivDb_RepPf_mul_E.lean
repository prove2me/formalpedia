-- Prove2me | Theorems.hex_8b.hex_2f.Thm_LateralTheory_DivDb_RepPf_mul_E
-- name    : LateralTheory.DivDb.RepPf.mul_E
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:48:59.109748+00:00
-- url     : https://prove2.me/theorems/8b2f4d21-26e1-5db8-8ec2-48c1c050a6ff
-- title:
--   Rep Pf: mul E
-- statement:
--   The Rep Pf construction uses the mul E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/MinCongr.lean#L144-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/MinCongr.lean#L144-L154

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_a9.hex_02.Def_Development_EtaleCohomology_DivisorCycles_MinCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.RepPf
variable {C : Type} [Field C] {N n : ℕ}
variable {p : Fin n → Mat C N} {E : Fin n → Fin n → Mat C N}

theorem LateralTheory.DivDb.RepPf.mul_E {R : Subalgebra C (Mat C N)} (hp : Sys p) (hM : MUnits R p E) {a : Mat C N}
    (ha : a ∈ R) (j : Fin n) : a * E j (bb E j) = ∑ i, coef p E a i j • E i (bb E i) := by sorry
