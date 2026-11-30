-- Prove2me | Theorems.hex_66.hex_61.Thm_GlobalTheory_PDA_PDPoly_isExpSer_prod
-- name    : GlobalTheory.PDA.PDPoly.isExpSer_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:07:58.68241+00:00
-- url     : https://prove2.me/theorems/66611fe9-e293-40bc-9cc4-00932478bd8b
-- title:
--   PDPoly: is Exp Ser prod
-- statement:
--   The PDPoly construction uses the is Exp Ser prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L164-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L164-L165

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_5d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersAugmentationIdeal
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B]
open PowerSeries Finset

theorem GlobalTheory.PDA.PDPoly.isExpSer_prod (Q : PDPoly B) (c : ℕ →₀ B) : IsExpSer (c.prod Q.expTerm) := by sorry
