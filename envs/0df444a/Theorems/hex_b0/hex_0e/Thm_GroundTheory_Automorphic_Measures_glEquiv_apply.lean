-- Prove2me | Theorems.hex_b0.hex_0e.Thm_GroundTheory_Automorphic_Measures_glEquiv_apply
-- name    : GroundTheory.Automorphic.Measures.glEquiv_apply
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T15:57:07.167424+00:00
-- url     : https://prove2.me/theorems/b00e4f5a-1d83-46f9-b8b8-9d2a1fbfc3b0
-- title:
--   Measures: gl Equiv apply
-- statement:
--   The Measures construction uses the gl Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MeasuresModulus.lean#L151-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MeasuresModulus.lean#L151-L152

import Mathlib
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_d7.hex_d1.Def_GroundTheory_AutomorphicForms_MeasuresModulus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Measure Topology Filter Set ValuativeRel
open scoped NNReal ENNReal Pointwise
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.Measures
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {F} {ι : Type*} [Fintype ι]
variable [DecidableEq ι]

theorem GroundTheory.Automorphic.Measures.glEquiv_apply (g : GL ι F) (x : ι → F) : glEquiv g x = (g : Matrix ι ι F).mulVec x := by sorry
