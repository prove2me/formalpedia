-- Prove2me | Theorems.hex_b4.hex_65.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isSmoothFn_anti_7902d5f78999
-- name    : P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isSmoothFn_anti_7902d5f78999
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:47:18.085083+00:00
-- url     : https://prove2.me/theorems/b465fb5f-598e-4cc3-807e-069bebbe6e5d
-- title:
--   P2 M Ground Theory Heights  Heights Inter Base Change is Smooth Fn anti 7902d5f78999: P2 M Ground Theory Heights  Heights Inter Base Change is Smooth Fn anti 7902d5f78999
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Base Change is Smooth Fn anti 7902d5f78999 construction uses the P2 M Ground Theory Heights  Heights Inter Base Change is Smooth Fn anti 7902d5f78999 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PBaseChange.lean#L102-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PBaseChange.lean#L102-L104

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

theorem P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isSmoothFn_anti_7902d5f78999 {P Q : Ideal (MRing ι ℂ)} (h : P ≤ Q) {g : MCone ι → ℝ}
    (hg : IsSmoothFn P g) : IsSmoothFn Q g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«BaseChange».«isSmoothFn_anti» := P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isSmoothFn_anti_7902d5f78999
