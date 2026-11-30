-- Prove2me | Theorems.hex_b3.hex_07.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_isMultiHomog_X_a7c2ed466746
-- name    : P2M_GroundTheory_Heights__Heights_ObjectsChow_isMultiHomog_X_a7c2ed466746
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:57:05.121134+00:00
-- url     : https://prove2.me/theorems/b307e413-37c8-5660-8426-fced816d12f7
-- title:
--   P2 M Ground Theory Heights  Heights Objects Chow is Multi Homog X a7c2ed466746: P2 M Ground Theory Heights  Heights Objects Chow is Multi Homog X a7c2ed466746
-- statement:
--   The P2 M Ground Theory Heights  Heights Objects Chow is Multi Homog X a7c2ed466746 construction uses the P2 M Ground Theory Heights  Heights Objects Chow is Multi Homog X a7c2ed466746 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PChowDegreeGeoNum.lean#L35-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PChowDegreeGeoNum.lean#L35-L46

import Mathlib
import Definitions.hex_7f.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowDegreeSection
import Definitions.hex_67.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowDegreeClosedPoint
import Definitions.hex_18.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsReductionModP
import Definitions.hex_5c.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsSectionCycleModP
import Definitions.hex_12.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsPointLengthModP
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_b8.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PChowDegreeGeoNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.ObjectsChow
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsMultiProjPrime geoNum divSupp multAt)

theorem P2M_GroundTheory_Heights__Heights_ObjectsChow_isMultiHomog_X_a7c2ed466746 {n : ℕ} (i : Fin n) :
    ReciprocityTheory.ChartRestriction.G.Geo.IsMultiHomog (X ⟨(), i⟩ : MRing (PBlk n)) (fun _ => 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ObjectsChow».«isMultiHomog_X» := P2M_GroundTheory_Heights__Heights_ObjectsChow_isMultiHomog_X_a7c2ed466746
