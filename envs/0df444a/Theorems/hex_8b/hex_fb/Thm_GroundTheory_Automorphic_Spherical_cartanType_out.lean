-- Prove2me | Theorems.hex_8b.hex_fb.Thm_GroundTheory_Automorphic_Spherical_cartanType_out
-- name    : GroundTheory.Automorphic.Spherical.cartanType_out
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:26:21.217558+00:00
-- url     : https://prove2.me/theorems/8bfb90bc-fe5f-5515-a9f1-ef4394aff359
-- title:
--   Spherical: cartan Type out
-- statement:
--   The Spherical construction uses the cartan Type out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeTriangular.lean#L110-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeTriangular.lean#L110-L113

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

theorem GroundTheory.Automorphic.Spherical.cartanType_out (g : GL (Fin n) F) :
    cartanType F n (QuotientGroup.mk g : GL (Fin n) F ⧸ integralGL F n).out = cartanType F n g := by sorry
