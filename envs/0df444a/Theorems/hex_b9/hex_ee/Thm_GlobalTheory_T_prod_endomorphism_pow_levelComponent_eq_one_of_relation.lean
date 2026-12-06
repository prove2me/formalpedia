-- Prove2me | Theorems.hex_b9.hex_ee.Thm_GlobalTheory_T_prod_endomorphism_pow_levelComponent_eq_one_of_relation
-- name    : GlobalTheory.T.prod_endomorphism_pow_levelComponent_eq_one_of_relation
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:41:55.579226+00:00
-- url     : https://prove2.me/theorems/b9eef5f5-cf04-56bc-bdeb-2de7f2631bbe
-- title:
--   T: prod endomorphism pow level Component eq one of relation
-- statement:
--   The T construction uses the prod endomorphism pow level Component eq one of relation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdEndomorphismPowLevelComponentEqOneOfRelationStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdEndomorphismPowLevelComponentEqOneOfRelationStatement.lean#L7-L8

import Mathlib
import Definitions.hex_85.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdEndomorphismPowLevelComponentEqOneOfRelation
import Mathlib
import Definitions.hex_b9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapSmulOfIsHausdorff
import Definitions.hex_c7.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdEndomorphismPowLevelComponentEqOneOfRelationStatement
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTLat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.prod_endomorphism_pow_levelComponent_eq_one_of_relation : ∀ (M : Type) [CommGroup M] (l : ℕ) [Fact l.Prime] (n : ℕ) (φ : Fin n → (M →* M)) (c : Fin n → ℤ_[l]), ∑ i, c i • Tate.map l (φ i) = 0 → ∀ (N : ℕ) (m : Fin n → ℤ), (∀ i, PadicInt.toZModPow N (c i) = (m i : ZMod (l ^ N))) → ∀ t : Tate l M, ∏ i, φ i (t.lev N) ^ m i = 1 := by sorry
