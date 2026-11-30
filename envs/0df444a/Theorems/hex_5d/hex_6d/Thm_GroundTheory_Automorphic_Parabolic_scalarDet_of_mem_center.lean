-- Prove2me | Theorems.hex_5d.hex_6d.Thm_GroundTheory_Automorphic_Parabolic_scalarDet_of_mem_center
-- name    : GroundTheory.Automorphic.Parabolic.scalarDet_of_mem_center
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T07:58:37.752173+00:00
-- url     : https://prove2.me/theorems/5d6ddedc-5893-540f-ac45-201107260998
-- title:
--   Parabolic: scalar Det of mem center
-- statement:
--   The Parabolic construction uses the scalar Det of mem center property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalSplittingPositivity.lean#L44-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalSplittingPositivity.lean#L44-L51

import Mathlib
import Definitions.hex_51.hex_eb.Def_GroundTheory_AutomorphicForms_CuspidalSplittingCoeff
import Definitions.hex_bd.hex_39.Def_GroundTheory_AutomorphicForms_CuspidalSplittingPositivity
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
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Function Topology ComplexConjugate
open scoped Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GroundTheory.Automorphic.Parabolic.scalarDet_of_mem_center {z : GL (Fin n) F} (hz : z ∈ Subgroup.center (GL (Fin n) F)) :
    scalarDet z = z ^ n := by sorry
