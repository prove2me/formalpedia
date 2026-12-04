-- Prove2me | Theorems.hex_96.hex_f7.Thm_GroundTheory_Automorphic_GodementJacquet_homSum_mul
-- name    : GroundTheory.Automorphic.GodementJacquet.homSum_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:54:26.860034+00:00
-- url     : https://prove2.me/theorems/96f7a70d-fc55-5bb4-95e0-c956a5691875
-- title:
--   Godement Jacquet: hom Sum mul
-- statement:
--   The Godement Jacquet construction uses the hom Sum mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLUnramified.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLUnramified.lean#L18-L24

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

theorem GroundTheory.Automorphic.GodementJacquet.homSum_mul (m : ℕ) (b : Fin m → ℂ) (t : ℂ) (k : ℕ) :
    homSum m (fun i ↦ t * b i) k = t ^ k * homSum m b k := by sorry
