-- Prove2me | Theorems.hex_6b.hex_d4.Thm_GroundTheory_Automorphic_Spherical_exists_eq_evalAt_comp_satakeTransform
-- name    : GroundTheory.Automorphic.Spherical.exists_eq_evalAt_comp_satakeTransform
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:31:59.505161+00:00
-- url     : https://prove2.me/theorems/6bd483a3-5645-5560-ad62-3d58e8eb30c0
-- title:
--   Spherical: exists eq eval At comp satake Transform
-- statement:
--   The Spherical construction uses the exists eq eval At comp satake Transform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Satake.lean#L106-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Satake.lean#L106-L119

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

theorem GroundTheory.Automorphic.Spherical.exists_eq_evalAt_comp_satakeTransform
    (ω : SphericalHecke μ (F := F) (n := n) →ₐ[ℂ] ℂ) :
    ∃ z : Fin n → ℂˣ, ω = (evalAt z).comp (satakeTransform μ) := by sorry
