-- Prove2me | Theorems.hex_ca.hex_2d.Thm_GlobalTheory_CompanionTheory_SW_SmallPair_det_bigM
-- name    : GlobalTheory.CompanionTheory.SW.SmallPair.det_bigM
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T12:09:54.0218+00:00
-- url     : https://prove2.me/theorems/ca2d1c77-30ce-4282-928d-378451360165
-- title:
--   Small Pair: det big M
-- statement:
--   The Small Pair construction uses the det big M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ExistsCuspReductionBound.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ExistsCuspReductionBound.lean#L54-L56

import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_ca.hex_65.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsCuspReductionBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.SmallPair

theorem GlobalTheory.CompanionTheory.SW.SmallPair.det_bigM {ι : Type} [Fintype ι] [DecidableEq ι] (τ : ι → ℂ)
    (h : ∀ w, 0 < (τ w).im) : (bigM τ).det = 1 := by sorry
