-- Prove2me | Theorems.hex_72.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isMultiHomogIdeal_extC_09a3e5983cf7
-- name    : P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isMultiHomogIdeal_extC_09a3e5983cf7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:28:30.111192+00:00
-- url     : https://prove2.me/theorems/72f6c3db-da13-458e-bb46-1f5593f4616a
-- title:
--   P2 M Ground Theory Heights  Heights Inter Base Change is Multi Homog Ideal ext C 09a3e5983cf7: P2 M Ground Theory Heights  Heights Inter Base Change is Multi Homog Ideal ext C 09a3e5983cf7
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Base Change is Multi Homog Ideal ext C 09a3e5983cf7 construction uses the P2 M Ground Theory Heights  Heights Inter Base Change is Multi Homog Ideal ext C 09a3e5983cf7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PBaseChange.lean#L81-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PBaseChange.lean#L81-L83

import Mathlib
import Definitions.hex_9a.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AnalyticResolutionHypothesesProjectiveLine
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_d9.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LocalMultRadical
import Definitions.hex_f9.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiHomogIdeal IsMultiProjPrime)
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.BaseChange
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isMultiHomogIdeal_extC_09a3e5983cf7 {P0 : Ideal (MRing ι ℚ)} (h : IsMultiHomogIdeal P0) :
    IsMultiHomogIdeal (extC P0) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«BaseChange».«isMultiHomogIdeal_extC» := P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isMultiHomogIdeal_extC_09a3e5983cf7
