-- Prove2me | Theorems.hex_9e.hex_87.Thm_GroundTheory_Automorphic_Spherical_nonempty_equiv_of_isSatakeParameter
-- name    : GroundTheory.Automorphic.Spherical.nonempty_equiv_of_isSatakeParameter
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:32:09.496876+00:00
-- url     : https://prove2.me/theorems/9e87259d-0b09-58ed-8528-915ca8f82660
-- title:
--   Spherical: nonempty equiv of is Satake Parameter
-- statement:
--   The Spherical construction uses the nonempty equiv of is Satake Parameter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Satake.lean#L258-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Satake.lean#L258-L283

import Mathlib
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Definitions.hex_69.hex_22.Def_GroundTheory_AutomorphicForms_Spherical
import Definitions.hex_d1.hex_9b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideLast
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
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
open MeasureTheory GLnLocal Iwasawa HeckeAlgebra HeckeAlgebraLevel AddMonoidAlgebra
open GroundTheory.Automorphic.Spherical
variable {n : ℕ}
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.Spherical.nonempty_equiv_of_isSatakeParameter {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (GL (Fin n) F) V}
    {σ : Representation ℂ (GL (Fin n) F) W} (hρ : IsSmooth ρ) (hσ : IsSmooth σ) [ρ.IsIrreducible]
    [σ.IsIrreducible] (hKρ : fixedVectors ρ (integralGL F n) ≠ ⊥)
    (hKσ : fixedVectors σ (integralGL F n) ≠ ⊥) {z : Fin n → ℂˣ} (hzρ : IsSatakeParameter ρ μ z)
    (hzσ : IsSatakeParameter σ μ z) : Nonempty (ρ.Equiv σ) := by sorry
