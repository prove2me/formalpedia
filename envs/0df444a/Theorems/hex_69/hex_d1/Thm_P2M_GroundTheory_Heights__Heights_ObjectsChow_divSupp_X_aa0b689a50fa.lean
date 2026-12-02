-- Prove2me | Theorems.hex_69.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_divSupp_X_aa0b689a50fa
-- name    : P2M_GroundTheory_Heights__Heights_ObjectsChow_divSupp_X_aa0b689a50fa
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:57:05.865228+00:00
-- url     : https://prove2.me/theorems/69d1b607-d269-5132-ae69-143b61f1247e
-- title:
--   P2 M Ground Theory Heights  Heights Objects Chow div Supp X aa0b689a50fa: P2 M Ground Theory Heights  Heights Objects Chow div Supp X aa0b689a50fa
-- statement:
--   The P2 M Ground Theory Heights  Heights Objects Chow div Supp X aa0b689a50fa construction uses the P2 M Ground Theory Heights  Heights Objects Chow div Supp X aa0b689a50fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PChowDegreeGeoNum.lean#L48-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PChowDegreeGeoNum.lean#L48-L56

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

theorem P2M_GroundTheory_Heights__Heights_ObjectsChow_divSupp_X_aa0b689a50fa {n e : ℕ} {W W' : Ideal (MRing (PBlk n))} {i : Fin n} (hW : IsMultiProjPrime W)
    (hdim : ringKrullDim (MRing (PBlk n) ⧸ W) = ((e + 1 + 1 : ℕ) : WithBot ℕ∞))
    (hi : (X ⟨(), i⟩ : MRing (PBlk n)) ∉ W) (hW' : W' ∈ divSupp W (X ⟨(), i⟩)) :
    IsMultiProjPrime W' ∧ W ≤ W' ∧ ringKrullDim (MRing (PBlk n) ⧸ W') = ((e + 1 : ℕ) : WithBot ℕ∞) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ObjectsChow».«divSupp_X» := P2M_GroundTheory_Heights__Heights_ObjectsChow_divSupp_X_aa0b689a50fa
