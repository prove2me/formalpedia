-- Prove2me | Theorems.hex_56.hex_60.Thm_GlobalTheory_CompanionTheory_AvgFree_Ord_contract
-- name    : GlobalTheory.CompanionTheory.AvgFree.Ord.contract
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:59:39.505256+00:00
-- url     : https://prove2.me/theorems/5660697c-575a-53fe-a66a-b606f4b4fb43
-- title:
--   Ord: contract
-- statement:
--   The Ord construction uses the contract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralOrderDataExistAtPlace.lean#L147-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralOrderDataExistAtPlace.lean#L147-L212

import Mathlib
import Definitions.hex_58.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EMatMulNegCol
import Definitions.hex_82.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FibreMassEq
import Definitions.hex_71.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegralClosureCompletedCMAlgebraCompactOpen
import Definitions.hex_2a.hex_d2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DictionaryStatement
import Definitions.hex_2f.hex_76.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_SpectralNormIntegrality_SpecInt
import Definitions.hex_1e.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOrderDataExistAtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AvgFree GlobalTheory.CompanionTheory.AvgFree.Ord
open MeasureTheory Filter Topology
open scoped ENNReal NNReal

theorem GlobalTheory.CompanionTheory.AvgFree.Ord.contract {K : Type} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [LocallyCompactSpace K]
    [SecondCountableTopology K] [T2Space K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K)
    [μ.IsAddHaarMeasure] (O : Subring K) (hc : IsCompact (O : Set K)) (ho : IsOpen (O : Set K)) (t : Kˣ)
    (ht : (t : K) ∈ O) (ht' : ((t⁻¹ : Kˣ) : K) ∉ O) :
    ∃ θ : ℝ≥0, θ < 1 ∧ ∀ Y : Set K, μ ((fun x => (t : K) * x) '' Y) = θ * μ Y := by sorry
