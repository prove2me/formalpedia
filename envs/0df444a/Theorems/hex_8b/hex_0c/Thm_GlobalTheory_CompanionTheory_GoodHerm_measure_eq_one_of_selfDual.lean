-- Prove2me | Theorems.hex_8b.hex_0c.Thm_GlobalTheory_CompanionTheory_GoodHerm_measure_eq_one_of_selfDual
-- name    : GlobalTheory.CompanionTheory.GoodHerm.measure_eq_one_of_selfDual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:11:33.725734+00:00
-- url     : https://prove2.me/theorems/8b0c6803-656a-5087-9f8e-ce180cb0a8f1
-- title:
--   Good Herm: measure eq one of self Dual
-- statement:
--   The Good Herm construction uses the measure eq one of self Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralHermitianVolumeOne.lean#L12-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralHermitianVolumeOne.lean#L12-L88

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_03.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_AdeleLC
import Definitions.hex_22.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralHermitianVolumeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GoodHerm
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory PositivityTheory.SiegelWeilFormula.Gunr PositivityTheory.PfSWUS.Loc Topology
open scoped TensorProduct

theorem GlobalTheory.CompanionTheory.GoodHerm.measure_eq_one_of_selfDual {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) (χ : V → V → ℂ) (hμ : SelfDual μ χ) (L : AddSubgroup V)
    (hO : IsOpen (L : Set V)) (hC : IsCompact (L : Set V)) (hadd : ∀ x x' y, χ (x + x') y = χ x y * χ x' y)
    (hcont : ∀ y, Continuous fun x => χ x y) (hann : ∀ y, (∀ x ∈ L, χ x y = 1) ↔ y ∈ L) : μ L = 1 := by sorry
