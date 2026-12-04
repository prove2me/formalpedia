-- Prove2me | Theorems.hex_9c.hex_c4.Thm_GroundTheory_Automorphic_AdelicGLn_nonempty_tensorDecomposition
-- name    : GroundTheory.Automorphic.AdelicGLn.nonempty_tensorDecomposition
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:43:42.272296+00:00
-- url     : https://prove2.me/theorems/9cc4c17b-5c02-5188-8823-270a96d91ecb
-- title:
--   Adelic GLn: nonempty tensor Decomposition
-- statement:
--   The Adelic GLn construction uses the nonempty tensor Decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/GeneralLinearIntegers.lean#L184-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/GeneralLinearIntegers.lean#L184-L204

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Definitions.hex_1d.hex_c8.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Existence
import Definitions.hex_cf.hex_61.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Uniqueness
import Definitions.hex_2f.hex_8e.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GeneralLinearIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open GroundTheory GroundTheory.Automorphic
open Filter Function Module Set NumberField IsDedekindDomain
open scoped _root_.RestrictedProduct
open GroundTheory.Automorphic.AdelicGLn
open RestrictedTensor
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}
variable {V : Type u} [AddCommGroup V] [Module ℂ V]
attribute [instance] TensorDecomposition.instAddCommGroup TensorDecomposition.instModule

theorem GroundTheory.Automorphic.AdelicGLn.nonempty_tensorDecomposition {ρ : Representation ℂ (FiniteAdelicGL K n) V}
    (hρ : IsAdmissible ρ) (hirr : ρ.IsIrreducible) : Nonempty (TensorDecomposition K n ρ) := by sorry
