-- Prove2me | Theorems.hex_a2.hex_19.Thm_GroundTheory_Automorphic_Spherical_evalAt_normalize
-- name    : GroundTheory.Automorphic.Spherical.evalAt_normalize
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:25:24.228986+00:00
-- url     : https://prove2.me/theorems/a219c421-12fd-5535-ac3b-38f9c9719b59
-- title:
--   Spherical: eval At normalize
-- statement:
--   The Spherical construction uses the eval At normalize property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeNormalized.lean#L165-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeNormalized.lean#L165-L172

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

theorem GroundTheory.Automorphic.Spherical.evalAt_normalize (z : Fin n → ℂˣ) (p : LaurentRing n) :
    evalAt z (normalize F n p) = evalAt (z * halfPoint F n) p := by sorry
