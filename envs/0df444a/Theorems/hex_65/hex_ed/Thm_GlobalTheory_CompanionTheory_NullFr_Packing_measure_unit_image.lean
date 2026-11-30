-- Prove2me | Theorems.hex_65.hex_ed.Thm_GlobalTheory_CompanionTheory_NullFr_Packing_measure_unit_image
-- name    : GlobalTheory.CompanionTheory.NullFr.Packing.measure_unit_image
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:36:14.333505+00:00
-- url     : https://prove2.me/theorems/65edf519-85bf-5065-8b53-b1006444c9c6
-- title:
--   Packing: measure unit image
-- statement:
--   The Packing construction uses the measure unit image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasureUnitImage.lean#L21-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasureUnitImage.lean#L21-L39

import Mathlib
import Definitions.hex_42.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFieldIdemOne
import Definitions.hex_63.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasureUnitImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter GlobalTheory.CompanionTheory.NullFr
open scoped NNReal ENNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NullFr GlobalTheory.CompanionTheory.NullFr.Packing

theorem GlobalTheory.CompanionTheory.NullFr.Packing.measure_unit_image {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [T2Space A] [MeasurableSpace A] [BorelSpace A] {md : Aˣ →* ℝ≥0} (hmd : IsHaarMod md)
    (h : Measure A) [h.IsAddHaarMeasure] (u : Aˣ) {K : Set A} (hK : IsCompact K) :
    h ((fun x : A => (u : A) * x) '' K) = md u * h K := by sorry
