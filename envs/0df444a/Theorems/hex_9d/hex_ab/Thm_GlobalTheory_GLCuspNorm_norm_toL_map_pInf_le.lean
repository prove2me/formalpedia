-- Prove2me | Theorems.hex_9d.hex_ab.Thm_GlobalTheory_GLCuspNorm_norm_toL_map_pInf_le
-- name    : GlobalTheory.GLCuspNorm.norm_toL_map_pInf_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:06:37.607288+00:00
-- url     : https://prove2.me/theorems/9dabfdb8-0a88-55bb-bb55-c71040c426b6
-- title:
--   GLCusp Norm: norm to L map p Inf le
-- statement:
--   The GLCusp Norm construction uses the norm to L map p Inf le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormToLMapPInfLe.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormToLMapPInfLe.lean#L24-L33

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

theorem GlobalTheory.GLCuspNorm.norm_toL_map_pInf_le : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), ∃ c : ℝ, 0 ≤ c ∧
    ∀ M : Matrix (Fin a) (Fin a) (Ad E),
      ‖toL (M.map (pInf E))‖ ≤ c * ‖GroundTheory.Automorphic.CuspidalSpectrum.archMat E a M‖ := by sorry
