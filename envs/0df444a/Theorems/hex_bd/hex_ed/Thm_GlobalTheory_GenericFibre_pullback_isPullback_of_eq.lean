-- Prove2me | Theorems.hex_bd.hex_ed.Thm_GlobalTheory_GenericFibre_pullback_isPullback_of_eq
-- name    : GlobalTheory.GenericFibre.pullback_isPullback_of_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T18:54:57.259476+00:00
-- url     : https://prove2.me/theorems/bdedeb04-13c2-5788-889a-085061ef831f
-- title:
--   Generic Fibre: pullback is Pullback of eq
-- statement:
--   The Generic Fibre construction uses the pullback is Pullback of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericFibreProjective.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericFibreProjective.lean#L15-L17

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_bb.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqMultiDiff
import Definitions.hex_0a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveModel
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_95.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibreProjective
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.FibreProj
noncomputable section
open GlobalTheory GlobalTheory.GenericFibre
open Limits

theorem GlobalTheory.GenericFibre.pullback_isPullback_of_eq {X Y' Z : Scheme.{0}} (a a' : X ⟶ Z) (b b' : Y' ⟶ Z) (ha : a = a') (hb : b = b') :
    IsPullback (pullback.fst a b) (pullback.snd a b) a' b' := by sorry
