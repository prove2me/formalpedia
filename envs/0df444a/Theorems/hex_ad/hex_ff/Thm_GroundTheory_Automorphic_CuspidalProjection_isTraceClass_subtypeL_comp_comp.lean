-- Prove2me | Theorems.hex_ad.hex_ff.Thm_GroundTheory_Automorphic_CuspidalProjection_isTraceClass_subtypeL_comp_comp
-- name    : GroundTheory.Automorphic.CuspidalProjection.isTraceClass_subtypeL_comp_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:49:36.67557+00:00
-- url     : https://prove2.me/theorems/adff8689-ea3a-5c1c-96dc-0f7107ad47a1
-- title:
--   Cuspidal Projection: is Trace Class subtype L comp comp
-- statement:
--   The Cuspidal Projection construction uses the is Trace Class subtype L comp comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/OrthogonalProjectionOntoCompSubtypeL.lean#L96-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/OrthogonalProjectionOntoCompSubtypeL.lean#L96-L107

import Mathlib
import Definitions.hex_a6.hex_8e.Def_GroundTheory_AutomorphicForms_CuspidalProjection_Global
import Definitions.hex_2c.hex_0c.Def_GroundTheory_AutomorphicForms_TraceClass
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_c5.hex_0a.Def_GroundTheory_AutomorphicForms_CuspidalProjection_OrthogonalProjectionOntoCompSubtypeL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise InnerProductSpace ComplexConjugate NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalProjection
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (V : Submodule ℂ H) [CompleteSpace V]

theorem GroundTheory.Automorphic.CuspidalProjection.isTraceClass_subtypeL_comp_comp {A B : V →L[ℂ] V} (hA : IsHilbertSchmidt A)
    (hB : IsHilbertSchmidt B) :
    IsTraceClass (V.subtypeL ∘L (A ∘L B) ∘L V.orthogonalProjectionOnto) := by sorry
