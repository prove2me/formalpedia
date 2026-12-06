-- Prove2me | Theorems.hex_b3.hex_d4.Thm_GlobalTheory_TateRel_prod_pow_eq_one
-- name    : GlobalTheory.TateRel.prod_pow_eq_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:11:23.863568+00:00
-- url     : https://prove2.me/theorems/b3d4d772-b2eb-5fb4-b6d7-22a67cae2260
-- title:
--   Tate Rel: prod pow eq one
-- statement:
--   The Tate Rel construction uses the prod pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdEndomorphismPowLevelComponentEqOneOfRelation.lean#L14-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdEndomorphismPowLevelComponentEqOneOfRelation.lean#L14-L31

import Mathlib
import Definitions.hex_b9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapSmulOfIsHausdorff
import Definitions.hex_85.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdEndomorphismPowLevelComponentEqOneOfRelation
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
open GlobalTheory GlobalTheory.TateRel

theorem GlobalTheory.TateRel.prod_pow_eq_one (M : Type) [CommGroup M] (l : ℕ) [Fact l.Prime] (n : ℕ)
    (φ : Fin n → (M →* M)) (c : Fin n → ℤ_[l]) (h : ∑ i, c i • Tate.map l (φ i) = 0) (N : ℕ)
    (m : Fin n → ℤ) (hm : ∀ i, PadicInt.toZModPow N (c i) = (m i : ZMod (l ^ N)))
    (t : Tate l M) : ∏ i, φ i (t.lev N) ^ m i = 1 := by sorry
