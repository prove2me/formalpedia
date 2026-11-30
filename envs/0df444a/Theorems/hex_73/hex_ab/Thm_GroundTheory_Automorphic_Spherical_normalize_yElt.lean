-- Prove2me | Theorems.hex_73.hex_ab.Thm_GroundTheory_Automorphic_Spherical_normalize_yElt
-- name    : GroundTheory.Automorphic.Spherical.normalize_yElt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:25:16.158846+00:00
-- url     : https://prove2.me/theorems/73ab4e3f-c72b-5d4c-bfe7-3efbaa2674ef
-- title:
--   Spherical: normalize y Elt
-- statement:
--   The Spherical construction uses the normalize y Elt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeNormalized.lean#L197-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeNormalized.lean#L197-L204

import Mathlib
import Definitions.hex_48.hex_d0.Def_GroundTheory_AutomorphicForms_SphericalIntegral
import Definitions.hex_a4.hex_4e.Def_GroundTheory_AutomorphicForms_SatakeSymmetric
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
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
open MeasureTheory GLnLocal Iwasawa Parabolic HeckeAlgebra AddMonoidAlgebra
open scoped NNReal
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}

theorem GroundTheory.Automorphic.Spherical.normalize_yElt (i : Fin n) :
    normalize F n (yElt F i) = sqrtQ F ^ ((n : ℤ) - 1) • monomial (Pi.single i 1) := by sorry
