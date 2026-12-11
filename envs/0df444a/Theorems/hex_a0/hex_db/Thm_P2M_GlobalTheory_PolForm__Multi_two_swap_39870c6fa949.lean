-- Prove2me | Theorems.hex_a0.hex_db.Thm_P2M_GlobalTheory_PolForm__Multi_two_swap_39870c6fa949
-- name    : P2M_GlobalTheory_PolForm__Multi_two_swap_39870c6fa949
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-11T05:51:15.344147+00:00
-- url     : https://prove2.me/theorems/a0db9de4-64a3-50ae-9988-233ee8f03d47
-- title:
--   P2 M Global Theory Pol Form  Multi two swap 39870c6fa949: P2 M Global Theory Pol Form  Multi two swap 39870c6fa949
-- statement:
--   The P2 M Global Theory Pol Form  Multi two swap 39870c6fa949 construction uses the P2 M Global Theory Pol Form  Multi two swap 39870c6fa949 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstChernEqSumCupInvariantForms.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstChernEqSumCupInvariantForms.lean#L32-L36

import Mathlib
import Definitions.hex_75.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMapCompDualMap
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_f9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernEqSumCupInvariantForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechKS
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PolForm

theorem P2M_GlobalTheory_PolForm__Multi_two_swap_39870c6fa949 {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] (u v : V) :
    exteriorPower.ιMulti K 2 ![u, v] = -exteriorPower.ιMulti K 2 ![v, u] := by sorry

alias «GlobalTheory».«PolForm».«ιMulti_two_swap» := P2M_GlobalTheory_PolForm__Multi_two_swap_39870c6fa949
