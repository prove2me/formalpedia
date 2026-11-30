-- Prove2me | Theorems.hex_b3.hex_5b.Thm_GroundTheory_Automorphic_Spherical_coeff_satake_ne_zero_of_maximal
-- name    : GroundTheory.Automorphic.Spherical.coeff_satake_ne_zero_of_maximal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:26:23.604772+00:00
-- url     : https://prove2.me/theorems/b35b26e7-b9b0-528c-b288-17b780188313
-- title:
--   Spherical: coeff satake ne zero of maximal
-- statement:
--   The Spherical construction uses the coeff satake ne zero of maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeTriangular.lean#L124-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeTriangular.lean#L124-L156

import Mathlib
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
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
open MeasureTheory GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.Spherical.coeff_satake_ne_zero_of_maximal {h : SphericalHecke μ (F := F) (n := n)} {ν : Fin n → ℤ}
    (hc : (h : HeckeAlgebra μ) (Cartan.diagPow F n ν) ≠ 0)
    (hmax : ∀ g, (h : HeckeAlgebra μ) g ≠ 0 → DomLE ν (cartanType F n g) → cartanType F n g = ν) :
    (satake μ h).coeff ν ≠ 0 := by sorry
