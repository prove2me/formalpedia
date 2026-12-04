-- Prove2me | Theorems.hex_60.hex_51.Thm_GroundTheory_Automorphic_Spherical_isSatakeParameter_comp
-- name    : GroundTheory.Automorphic.Spherical.isSatakeParameter_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:32:34.846322+00:00
-- url     : https://prove2.me/theorems/605168cc-fe2a-512f-9f99-a3f49f6b3050
-- title:
--   Spherical: is Satake Parameter comp
-- statement:
--   The Spherical construction uses the is Satake Parameter comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Satake.lean#L205-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Satake.lean#L205-L209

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

theorem GroundTheory.Automorphic.Spherical.isSatakeParameter_comp {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin n) F) V} {z : Fin n → ℂˣ} (hz : IsSatakeParameter ρ μ z)
    (σ : Equiv.Perm (Fin n)) : IsSatakeParameter ρ μ (z ∘ σ) := by sorry
