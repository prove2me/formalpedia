-- Prove2me | Theorems.hex_aa.hex_8f.Thm_GroundTheory_Automorphic_Spherical_exists_eq_sphericalCharacter
-- name    : GroundTheory.Automorphic.Spherical.exists_eq_sphericalCharacter
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:24:11.873518+00:00
-- url     : https://prove2.me/theorems/aa8ff56f-2455-5da3-980a-ca08fb3b6e45
-- title:
--   Spherical: exists eq spherical Character
-- statement:
--   The Spherical construction uses the exists eq spherical Character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Spherical.lean#L27-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Spherical.lean#L27-L38

import Mathlib
import Definitions.hex_48.hex_d0.Def_GroundTheory_AutomorphicForms_SphericalIntegral
import Definitions.hex_69.hex_22.Def_GroundTheory_AutomorphicForms_Spherical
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
open MeasureTheory GLnLocal Iwasawa Parabolic HeckeAlgebra HeckeAlgebraLevel
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.Spherical.exists_eq_sphericalCharacter (ω : SphericalHecke μ (F := F) (n := n) →ₐ[ℂ] ℂ) :
    ∃ χ : levi F n (id : Fin n → Fin n) →* ℂ, ∃ hχ : IsUnramified χ, ω = sphericalCharacter μ hχ := by sorry
