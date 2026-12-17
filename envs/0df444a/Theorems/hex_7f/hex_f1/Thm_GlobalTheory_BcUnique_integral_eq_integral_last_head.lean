-- Prove2me | Theorems.hex_7f.hex_f1.Thm_GlobalTheory_BcUnique_integral_eq_integral_last_head
-- name    : GlobalTheory.BcUnique.integral_eq_integral_last_head
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:13:52.937164+00:00
-- url     : https://prove2.me/theorems/7ff1b0d2-2e01-57ab-87aa-46bbb1cd7a2a
-- title:
--   Bc Unique: integral eq integral last head
-- statement:
--   The Bc Unique construction uses the integral eq integral last head property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralProductFubiniComplexLine.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralProductFubiniComplexLine.lean#L25-L34

import Mathlib
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Definitions.hex_3d.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeadLastMeasMeasurePreserving
import Definitions.hex_48.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralProductFubiniComplexLine
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.BcUnique
open scoped ContDiff Real Topology
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BcUnique

theorem GlobalTheory.BcUnique.integral_eq_integral_last_head (f : V (1 + 1) → ℝ) (hf : Integrable f) :
    ∫ x, f x = ∫ w : ℂ, ∫ v : V 1, f (appendV 1 1 (v, EuclideanSpace.single 0 w)) := by sorry
