-- Prove2me | Theorems.hex_d5.hex_61.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftSectionSeparation_zcomb_eq_08073bd857a8
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftSectionSeparation_zcomb_eq_08073bd857a8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:11:29.370302+00:00
-- url     : https://prove2.me/theorems/d561de46-e4d9-5c57-bf24-96e262ef1325
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Shift Section Separation zcomb eq 08073bd857a8: P2 M Ground Theory Heights  Heights Hilbert Samuel Shift Section Separation zcomb eq 08073bd857a8
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Shift Section Separation zcomb eq 08073bd857a8 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Shift Section Separation zcomb eq 08073bd857a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PShiftSectionSeparation.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PShiftSectionSeparation.lean#L36-L42

import Mathlib
import Definitions.hex_4c.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftSectionSeparation
import Definitions.hex_6a.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallSectionPointHeight
import Definitions.hex_af.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_ImportsAlt
import Definitions.hex_33.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveDivVertical
import Definitions.hex_53.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSmoothHermConstLine
import Definitions.hex_d2.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample
import Definitions.hex_61.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PZhangLowerX
import Definitions.hex_04.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PFsLineSmooth
import Definitions.hex_2d.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftSectionSeparation
import Theorems.hex_d2.hex_02.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_inter_powLine_73e11ea1afb0
import Theorems.hex_f2.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_inter_tensor_535c04646f1c
import Theorems.hex_f6.hex_84.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_isSmoothHerm_constLine_57fa38cec3e1
import Theorems.hex_4c.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_isSmoothHerm_powLine_0fa680ec5448

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet (powLine constLine isSmoothHerm_powLine isSmoothHerm_constLine
  inter_tensor inter_powLine)
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ShiftSectionSeparation
variable {K : Type} [Fintype K] {ι : K → Type}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftSectionSeparation_zcomb_eq_08073bd857a8 [∀ k, Fintype (ι k)] (A H : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) (q : ℕ) :
    HermLine.zcomb A H (q : ℤ) 1 = (powLine A q).tensor H := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ShiftSectionSeparation».«zcomb_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftSectionSeparation_zcomb_eq_08073bd857a8
