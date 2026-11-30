-- Prove2me | Theorems.hex_a2.hex_6d.Thm_GroundTheory_Automorphic_Spherical_sphericalWhittaker_torusPow_add_lamS
-- name    : GroundTheory.Automorphic.Spherical.sphericalWhittaker_torusPow_add_lamS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:47:11.193637+00:00
-- url     : https://prove2.me/theorems/a26d9585-a38d-50f7-af64-1fd7785fb4e8
-- title:
--   Spherical: spherical Whittaker torus Pow add lam S
-- statement:
--   The Spherical construction uses the spherical Whittaker torus Pow add lam S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldWhittaker.lean#L252-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldWhittaker.lean#L252-L263

import Mathlib
import Definitions.hex_7f.hex_1d.Def_GroundTheory_AutomorphicForms_MacdonaldFormula
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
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
open scoped ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue''
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.Spherical.sphericalWhittaker_torusPow_add_lamS {ψ₀ : AddChar F ℂ} (hψ₀ : ∀ x ∈ 𝒪[F], ψ₀ x = 1)
    (z : Fin n → ℂˣ) {l : Fin n → ℤ} (hl : Antitone l) (S : Finset (Fin n)) :
    sphericalWhittaker ψ₀ z (torusPow F n (l + lamS S)) =
      halfModulus F (l + lamS S) * evalAt z (schur (l + lamS S)) := by sorry
