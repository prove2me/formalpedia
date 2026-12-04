-- Prove2me | Theorems.hex_8c.hex_15.Thm_GroundTheory_Automorphic_GodementJacquet_norm_lt_one_of_summable
-- name    : GroundTheory.Automorphic.GodementJacquet.norm_lt_one_of_summable
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:57:24.00388+00:00
-- url     : https://prove2.me/theorems/8c150497-7c7a-5b47-a972-f2d014c48ef4
-- title:
--   Godement Jacquet: norm lt one of summable
-- statement:
--   The Godement Jacquet construction uses the norm lt one of summable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLUnramified.lean#L26-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLUnramified.lean#L26-L92

import Mathlib
import Definitions.hex_c6.hex_61.Def_GroundTheory_AutomorphicForms_GL2_GJUnramified
import Definitions.hex_02.hex_87.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology Metric
open scoped ValuativeRel
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa Polynomial Spherical HeckeAlgebra

theorem GroundTheory.Automorphic.GodementJacquet.norm_lt_one_of_summable {m : ℕ} {b : Fin m → ℂ} (h : Summable fun k ↦ ‖homSum m b k‖) (i : Fin m) :
    ‖b i‖ < 1 := by sorry
