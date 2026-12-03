-- Prove2me | Theorems.hex_a7.hex_89.Thm_GroundTheory_Automorphic_Spherical_exists_subquotient_principalSeries
-- name    : GroundTheory.Automorphic.Spherical.exists_subquotient_principalSeries
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:24:31.947731+00:00
-- url     : https://prove2.me/theorems/a789cf5b-0725-526c-8473-6bc3185e2c1e
-- title:
--   Spherical: exists subquotient principal Series
-- statement:
--   The Spherical construction uses the exists subquotient principal Series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Spherical.lean#L42-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Spherical.lean#L42-L130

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

theorem GroundTheory.Automorphic.Spherical.exists_subquotient_principalSeries {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin n) F) V} (hρ : IsSmooth ρ) [ρ.IsIrreducible]
    (hK : fixedVectors ρ (integralGL F n) ≠ ⊥) :
    ∃ χ : levi F n (id : Fin n → Fin n) →* ℂ, IsUnramified χ ∧
      ∃ W : Subrepresentation (principalSeries F n χ),
        ∃ f : Representation.IntertwiningMap W.toRepresentation ρ, Function.Surjective f := by sorry
