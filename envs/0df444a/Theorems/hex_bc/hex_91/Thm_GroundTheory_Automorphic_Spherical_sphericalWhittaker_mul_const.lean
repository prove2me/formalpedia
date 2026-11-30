-- Prove2me | Theorems.hex_bc.hex_91.Thm_GroundTheory_Automorphic_Spherical_sphericalWhittaker_mul_const
-- name    : GroundTheory.Automorphic.Spherical.sphericalWhittaker_mul_const
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:48:26.773983+00:00
-- url     : https://prove2.me/theorems/bc91b06e-d7ad-5044-ac08-1aadec082795
-- title:
--   Spherical: spherical Whittaker mul const
-- statement:
--   The Spherical construction uses the spherical Whittaker mul const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldWhittakerHecke.lean#L214-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldWhittakerHecke.lean#L214-L232

import Mathlib
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
import Definitions.hex_af.hex_10.Def_GroundTheory_AutomorphicForms_MacdonaldWhittakerHecke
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
open GroundTheory.Automorphic.Spherical
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Finset
open scoped ValuativeRel Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.Spherical.sphericalWhittaker_mul_const {ψ₀ : AddChar F ℂ} (hψ₀ : ∀ x ∈ 𝒪[F], ψ₀ x = 1)
    (z : Fin n → ℂˣ) (g : GL (Fin n) F) (c : ℤ) :
    sphericalWhittaker ψ₀ z (g * torusPow F n (fun _ => c)) =
      monomialChar (fun _ : Fin n => c) z * sphericalWhittaker ψ₀ z g := by sorry
