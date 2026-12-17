-- Prove2me | Theorems.hex_70.hex_5c.Thm_GlobalTheory_BcUnique_DensPull_wl_mul_rho
-- name    : GlobalTheory.BcUnique.DensPull.wl_mul_rho
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:36:01.009569+00:00
-- url     : https://prove2.me/theorems/705c5285-fc57-5433-a578-69758868fcd4
-- title:
--   Dens Pull: wl mul rho
-- statement:
--   The Dens Pull construction uses the wl mul rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DensityStandardVolumeFormProduct.lean#L63-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DensityStandardVolumeFormProduct.lean#L63-L69

import Mathlib
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Definitions.hex_11.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensMulPullHeadL
import Definitions.hex_ff.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityStandardVolumeFormProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.BcUnique
open scoped ContDiff Real Topology
open GlobalTheory GlobalTheory.BcUnique GlobalTheory.BcUnique.DensPull
open GlobalTheory.LocFub GlobalTheory.LocFub.TopDens

theorem GlobalTheory.BcUnique.DensPull.wl_mul_rho (a : Alt (1 + 1)) : wl * a = wl * rho a := by sorry
