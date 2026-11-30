-- Prove2me | Theorems.hex_bf.hex_7a.Thm_GroundTheory_Automorphic_Anisotropic_det_trHom_mul_self
-- name    : GroundTheory.Automorphic.Anisotropic.det_trHom_mul_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:00:39.436846+00:00
-- url     : https://prove2.me/theorems/bf7a313a-2bb7-53a0-8587-83476598604d
-- title:
--   Anisotropic: det tr Hom mul self
-- statement:
--   The Anisotropic construction uses the det tr Hom mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicUnitaryRes.lean#L208-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicUnitaryRes.lean#L208-L217

import Mathlib
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AnisotropicRestrict
import Definitions.hex_86.hex_1e.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups
import Definitions.hex_d3.hex_48.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Module Matrix TensorProduct
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {K E : Type*} [Field K] [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ K E)
variable (R : Type*) [CommRing R] [Algebra K R] {R' : Type*} [CommRing R'] [Algebra K R']
local notation "𝒩" => Fintype.card (ι × κ)
variable {R}
variable (R)
variable {R}
variable (R)

theorem GroundTheory.Automorphic.Anisotropic.det_trHom_mul_self (H : Matrix ι ι E) (hH : IsUnit H.det) (g : unitaryPoints K E H R) :
    (trHom b R (g : GL ι (R ⊗[K] E)) : Matrix (Fin 𝒩) (Fin 𝒩) R).det *
      (trHom b R (g : GL ι (R ⊗[K] E)) : Matrix (Fin 𝒩) (Fin 𝒩) R).det = 1 := by sorry
