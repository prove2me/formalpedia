-- Prove2me | Theorems.hex_72.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_linForm_single_82cba8bd1c69
-- name    : P2M_GroundTheory_Heights__Heights_ObjectsChow_linForm_single_82cba8bd1c69
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:56:50.177129+00:00
-- url     : https://prove2.me/theorems/721e72c0-691f-5168-b599-7a203c7489a1
-- title:
--   P2 M Ground Theory Heights  Heights Objects Chow lin Form single 82cba8bd1c69: P2 M Ground Theory Heights  Heights Objects Chow lin Form single 82cba8bd1c69
-- statement:
--   The P2 M Ground Theory Heights  Heights Objects Chow lin Form single 82cba8bd1c69 construction uses the P2 M Ground Theory Heights  Heights Objects Chow lin Form single 82cba8bd1c69 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PChowDegreeGeoNum.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PChowDegreeGeoNum.lean#L32-L33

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

theorem P2M_GroundTheory_Heights__Heights_ObjectsChow_linForm_single_82cba8bd1c69 {F : Type} [Field F] {n : ℕ} (i : Fin n) : linForm (Pi.single i (1 : F)) = X i := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ObjectsChow».«linForm_single» := P2M_GroundTheory_Heights__Heights_ObjectsChow_linForm_single_82cba8bd1c69
