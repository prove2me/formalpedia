-- Prove2me | Theorems.hex_a6.hex_64.Thm_GroundTheory_Automorphic_AdelicGLn_finrank_fixedVectors_integralGL_le_one
-- name    : GroundTheory.Automorphic.AdelicGLn.finrank_fixedVectors_integralGL_le_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T05:36:25.165151+00:00
-- url     : https://prove2.me/theorems/a664a34a-1999-5eaa-8974-8870b4396d12
-- title:
--   Adelic GLn: finrank fixed Vectors integral GL le one
-- statement:
--   The Adelic GLn construction uses the finrank fixed Vectors integral GL le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/GeneralLinearIntegers.lean#L83-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/GeneralLinearIntegers.lean#L83-L92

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

theorem GroundTheory.Automorphic.AdelicGLn.finrank_fixedVectors_integralGL_le_one {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {W : Type*} [AddCommGroup W]
    [Module ℂ W] {σ : Representation ℂ (GL (Fin n) F) W} (hσ : IsSmooth σ)
    (hirr : σ.IsIrreducible) :
    Module.finrank ℂ (fixedVectors σ (GLnLocal.integralGL F n)) ≤ 1 := by sorry
