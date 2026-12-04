-- Prove2me | Theorems.hex_74.hex_22.Thm_GroundTheory_Automorphic_GJStandardL_matrixCoeff_inv_eq_contragredient
-- name    : GroundTheory.Automorphic.GJStandardL.matrixCoeff_inv_eq_contragredient
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:20:59.64975+00:00
-- url     : https://prove2.me/theorems/742267e8-17e5-5ef0-b645-1384c442a5a8
-- title:
--   GJStandard L: matrix Coeff inv eq contragredient
-- statement:
--   The GJStandard L construction uses the matrix Coeff inv eq contragredient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLDual.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLDual.lean#L19-L23

import Mathlib
import Definitions.hex_02.hex_87.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLUnramified
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_16.hex_45.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal Parabolic
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem GroundTheory.Automorphic.GJStandardL.matrixCoeff_inv_eq_contragredient (π : Representation ℂ (GL (Fin n) F) V) (v₀ : V)
    {ℓ₀ : Module.Dual ℂ V} (hℓ₀ : ℓ₀ ∈ smoothVectors (Representation.dual π)) (g : GL (Fin n) F) :
    Parabolic.matrixCoeff π v₀ ℓ₀ g⁻¹ =
      Parabolic.matrixCoeff (contragredient π) ⟨ℓ₀, hℓ₀⟩ (evalSmooth π v₀) g := by sorry
