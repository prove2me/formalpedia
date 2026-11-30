-- Prove2me | Theorems.hex_7d.hex_45.Thm_GlobalTheory_SnMass_ProdQuot_isHaarMeasure_of_sigmaFinite
-- name    : GlobalTheory.SnMass.ProdQuot.isHaarMeasure_of_sigmaFinite
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:11:52.47753+00:00
-- url     : https://prove2.me/theorems/7d450d2a-748f-59f2-bcae-39720f392187
-- title:
--   Prod Quot: is Haar Measure of sigma Finite
-- statement:
--   The Prod Quot construction uses the is Haar Measure of sigma Finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsHaarMeasureOfSigmaFinite.lean#L12-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsHaarMeasureOfSigmaFinite.lean#L12-L28

import Mathlib
import Definitions.hex_e7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMeasurableLintegralCosetEqOneClosedSubgrou
import Definitions.hex_a9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralFintypeProd
import Definitions.hex_55.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHaarMeasureOfSigmaFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.ProdQuot

theorem GlobalTheory.SnMass.ProdQuot.isHaarMeasure_of_sigmaFinite {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [LocallyCompactSpace H] (ν : Measure H)
    [SigmaFinite ν] [ν.IsMulLeftInvariant] (hν : ν ≠ 0) : ν.IsHaarMeasure := by sorry
