-- Prove2me | Theorems.hex_a7.hex_d4.Thm_GlobalTheory_GaugeEx_continuous_distribHaarChar_units
-- name    : GlobalTheory.GaugeEx.continuous_distribHaarChar_units
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:43:23.082441+00:00
-- url     : https://prove2.me/theorems/a7d4564e-10a6-51bc-8abb-c4ceb9455a0c
-- title:
--   Gauge Ex: continuous distrib Haar Char units
-- statement:
--   The Gauge Ex construction uses the continuous distrib Haar Char units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousDistribHaarCharUnits.lean#L8-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousDistribHaarCharUnits.lean#L8-L51

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx Filter
open scoped TensorProduct NNReal ENNReal Pointwise
open GlobalTheory GlobalTheory.GaugeEx

theorem GlobalTheory.GaugeEx.continuous_distribHaarChar_units (R : Type) [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [LocallyCompactSpace R]
    [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R] :
    Continuous (fun u : Rˣ => distribHaarChar R u) := by sorry
