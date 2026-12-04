-- Prove2me | Theorems.hex_86.hex_a1.Thm_GlobalTheory_GLCuspNorm_norm_pInf_le
-- name    : GlobalTheory.GLCuspNorm.norm_pInf_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:07:44.564394+00:00
-- url     : https://prove2.me/theorems/86a18316-0fe9-5fd4-8e4b-5f17558b555a
-- title:
--   GLCusp Norm: norm p Inf le
-- statement:
--   The GLCusp Norm construction uses the norm p Inf le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormToLMapPInfLe.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormToLMapPInfLe.lean#L14-L22

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_81.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormToLMapPInfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.GLCuspNorm
open scoped Classical

theorem GlobalTheory.GLCuspNorm.norm_pInf_le (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (x : Ad E) :
    ‖pInf E x‖ ≤ ‖InfiniteAdeleRing.ringEquiv_mixedSpace E x.1‖ := by sorry
