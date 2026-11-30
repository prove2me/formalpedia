-- Prove2me | Theorems.hex_68.hex_4e.Thm_GlobalTheory_CompanionTheory_SW_Core0_tsum_split
-- name    : GlobalTheory.CompanionTheory.SW.Core0.tsum_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:26:50.475807+00:00
-- url     : https://prove2.me/theorems/684e7c0b-93d1-5b92-9f21-5a1e38880a79
-- title:
--   Core0: tsum split
-- statement:
--   The Core0 construction uses the tsum split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaussianFourierSelfDualAdelic.lean#L323-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaussianFourierSelfDualAdelic.lean#L323-L334

import Mathlib
import Definitions.hex_61.hex_79.Def_Development_WeilBound_CoreStatements_ThetaDilations_BoundedA
import Definitions.hex_71.hex_cc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RealQuadraticFormLemma
import Definitions.hex_1e.hex_7d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SchurFunctionSmoothRightInvariant
import Definitions.hex_a9.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaussianFourierSelfDualAdelic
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core0

theorem GlobalTheory.CompanionTheory.SW.Core0.tsum_split {α : Type} (f : α → ℝ≥0∞) (p : α → Prop) (z : α) (hz : p z) :
    ∑' x : {x // p x}, f x.1 = f z + ∑' x : {x // x ≠ z ∧ p x}, f x.1 := by sorry
