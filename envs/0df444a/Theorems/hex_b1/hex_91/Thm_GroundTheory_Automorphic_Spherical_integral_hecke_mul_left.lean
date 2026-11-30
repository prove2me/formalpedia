-- Prove2me | Theorems.hex_b1.hex_91.Thm_GroundTheory_Automorphic_Spherical_integral_hecke_mul_left
-- name    : GroundTheory.Automorphic.Spherical.integral_hecke_mul_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:47:11.295522+00:00
-- url     : https://prove2.me/theorems/b1911b19-f043-566c-81df-377135ac4590
-- title:
--   Spherical: integral hecke mul left
-- statement:
--   The Spherical construction uses the integral hecke mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldWhittaker.lean#L241-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldWhittaker.lean#L241-L250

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

theorem GroundTheory.Automorphic.Spherical.integral_hecke_mul_left (h : SphericalHecke μ (F := F) (n := n)) (f : GL (Fin n) F → ℂ)
    {k : GL (Fin n) F} (hk : k ∈ integralGL F n) :
    ∫ x, (h : HeckeAlgebra μ) x * f (k * x) ∂μ = ∫ x, (h : HeckeAlgebra μ) x * f x ∂μ := by sorry
