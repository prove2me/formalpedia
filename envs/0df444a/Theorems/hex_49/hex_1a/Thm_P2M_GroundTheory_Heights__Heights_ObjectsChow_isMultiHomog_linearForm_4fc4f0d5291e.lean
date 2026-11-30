-- Prove2me | Theorems.hex_49.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_isMultiHomog_linearForm_4fc4f0d5291e
-- name    : P2M_GroundTheory_Heights__Heights_ObjectsChow_isMultiHomog_linearForm_4fc4f0d5291e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:49:30.996273+00:00
-- url     : https://prove2.me/theorems/491a7581-4bff-4c88-ad1b-3b7dedb6af5e
-- title:
--   P2 M Ground Theory Heights  Heights Objects Chow is Multi Homog linear Form 4fc4f0d5291e: P2 M Ground Theory Heights  Heights Objects Chow is Multi Homog linear Form 4fc4f0d5291e
-- statement:
--   The P2 M Ground Theory Heights  Heights Objects Chow is Multi Homog linear Form 4fc4f0d5291e construction uses the P2 M Ground Theory Heights  Heights Objects Chow is Multi Homog linear Form 4fc4f0d5291e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PObjectsVertPartEq.lean#L32-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PObjectsVertPartEq.lean#L32-L42

import Mathlib
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_f5.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowDegreeGeoNum
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_ac.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PObjectsVertPartEq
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
open MvPolynomial NumberField VerticalPartMultiplicity
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk)

theorem P2M_GroundTheory_Heights__Heights_ObjectsChow_isMultiHomog_linearForm_4fc4f0d5291e {n : ℕ} (u : Fin n → ℤ) :
    ReciprocityTheory.ChartRestriction.G.Geo.IsMultiHomog (IndefiniteRowSideFullHecke.ArithBezout.linForm u) (fun _ => 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ObjectsChow».«isMultiHomog_linearForm» := P2M_GroundTheory_Heights__Heights_ObjectsChow_isMultiHomog_linearForm_4fc4f0d5291e
