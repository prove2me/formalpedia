-- Prove2me | Theorems.hex_98.hex_81.Thm_GroundTheory_Automorphic_AutomorphicForm_CuspidalAutomorphicRepresentation_nonempty_adelicDecomposition
-- name    : GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation.nonempty_adelicDecomposition
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:40:03.805176+00:00
-- url     : https://prove2.me/theorems/98817d72-1768-5411-9ca3-8067b54f239f
-- title:
--   Cuspidal Automorphic Representation: nonempty adelic Decomposition
-- statement:
--   The Cuspidal Automorphic Representation construction uses the nonempty adelic Decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CuspidalRep.lean#L130-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CuspidalRep.lean#L130-L132

import Mathlib
import Definitions.hex_e9.hex_3d.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCuspSplit
import Definitions.hex_91.hex_40.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible
import Definitions.hex_71.hex_c2.Def_GroundTheory_AutomorphicForms_GL2Classical_Irreducible
import Definitions.hex_7b.hex_99.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRep
import Theorems.hex_f4.hex_0a.Thm_GroundTheory_Automorphic_AutomorphicForm_CuspidalAutomorphicRep_nonempty_adelicDecomposition
import Theorems.hex_a5.hex_cc.Thm_GroundTheory_Automorphic_AutomorphicForm_nonempty_adelicDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.AutomorphicForm
open NumberField MeasureTheory CuspidalSpectrum Polynomial UnitaryAdmissible
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation

theorem GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation.nonempty_adelicDecomposition (π : CuspidalAutomorphicRepresentation K n) :
    Nonempty (AdelicDecomposition π.toModule) := by sorry
