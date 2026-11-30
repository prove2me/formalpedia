-- Prove2me | Theorems.hex_94.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_sC_not_mem_a5e61ceac2f8
-- name    : P2M_GroundTheory_Heights__Heights_Inter_BaseChange_sC_not_mem_a5e61ceac2f8
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:39:56.059438+00:00
-- url     : https://prove2.me/theorems/94a34905-f949-4971-b2bf-2328a1a8cd0a
-- title:
--   P2 M Ground Theory Heights  Heights Inter Base Change s C not mem a5e61ceac2f8: P2 M Ground Theory Heights  Heights Inter Base Change s C not mem a5e61ceac2f8
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Base Change s C not mem a5e61ceac2f8 construction uses the P2 M Ground Theory Heights  Heights Inter Base Change s C not mem a5e61ceac2f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PBaseChange.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PBaseChange.lean#L69-L71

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

theorem P2M_GroundTheory_Heights__Heights_Inter_BaseChange_sC_not_mem_a5e61ceac2f8 {P0 : Ideal (MRing ι ℚ)} {Z : Ideal (MRing ι ℂ)}
    (h : Z.comap (MvPolynomial.map (algebraMap ℚ ℂ)) = P0) {s : MRing ι ℚ} (hs : s ∉ P0) :
    sC s ∉ Z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«BaseChange».«sC_not_mem» := P2M_GroundTheory_Heights__Heights_Inter_BaseChange_sC_not_mem_a5e61ceac2f8
