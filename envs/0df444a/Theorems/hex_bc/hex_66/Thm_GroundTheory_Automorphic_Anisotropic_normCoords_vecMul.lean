-- Prove2me | Theorems.hex_bc.hex_66.Thm_GroundTheory_Automorphic_Anisotropic_normCoords_vecMul
-- name    : GroundTheory.Automorphic.Anisotropic.normCoords_vecMul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:46:20.147237+00:00
-- url     : https://prove2.me/theorems/bc662cb1-f4bb-55b4-8cb7-8ce1d105dc7c
-- title:
--   Anisotropic: norm Coords vec Mul
-- statement:
--   The Anisotropic construction uses the norm Coords vec Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicDivision.lean#L115-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicDivision.lean#L115-L129

import Mathlib
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AnisotropicRestrict
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_3c.hex_74.Def_GroundTheory_AutomorphicForms_AnisotropicDivision
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Module Matrix TensorProduct NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {K : Type*} [Field K] {κ : Type*} [Fintype κ] [DecidableEq κ]
variable [NumberField K] {D : Type*} [DivisionRing D] [Algebra K D] {d : ℕ} (b : Basis (Fin d) K D)

theorem GroundTheory.Automorphic.Anisotropic.normCoords_vecMul (x : (𝔸[K] ⊗[K] D)ˣ) (ξv : Fin d → K) :
    normCoords b 𝔸[K] (Reduction.ratVec ξv ᵥ* rmat b 𝔸[K] x) =
      (AdelicGLn.det K d (rmatUnits b 𝔸[K] x) : 𝔸[K]) • Reduction.ratVec (normCoords b K ξv) := by sorry
