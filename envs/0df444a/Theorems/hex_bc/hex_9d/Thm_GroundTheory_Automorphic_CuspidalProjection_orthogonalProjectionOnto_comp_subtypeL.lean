-- Prove2me | Theorems.hex_bc.hex_9d.Thm_GroundTheory_Automorphic_CuspidalProjection_orthogonalProjectionOnto_comp_subtypeL
-- name    : GroundTheory.Automorphic.CuspidalProjection.orthogonalProjectionOnto_comp_subtypeL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:20:24.365154+00:00
-- url     : https://prove2.me/theorems/bc9df5f6-7e39-588c-bff5-f933a5551cdb
-- title:
--   Cuspidal Projection: orthogonal Projection Onto comp subtype L
-- statement:
--   The Cuspidal Projection construction uses the orthogonal Projection Onto comp subtype L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/OrthogonalProjectionOntoCompSubtypeL.lean#L87-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/OrthogonalProjectionOntoCompSubtypeL.lean#L87-L89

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

theorem GroundTheory.Automorphic.CuspidalProjection.orthogonalProjectionOnto_comp_subtypeL :
    V.orthogonalProjectionOnto ∘L V.subtypeL = ContinuousLinearMap.id ℂ V := by sorry
