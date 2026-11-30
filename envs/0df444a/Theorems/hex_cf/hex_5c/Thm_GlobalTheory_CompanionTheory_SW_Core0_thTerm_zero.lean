-- Prove2me | Theorems.hex_cf.hex_5c.Thm_GlobalTheory_CompanionTheory_SW_Core0_thTerm_zero
-- name    : GlobalTheory.CompanionTheory.SW.Core0.thTerm_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:27:32.886797+00:00
-- url     : https://prove2.me/theorems/cf5cbe96-a348-57b2-b698-4dc45117e77b
-- title:
--   Core0: th Term zero
-- statement:
--   The Core0 construction uses the th Term zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaussianFourierSelfDualAdelic.lean#L336-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaussianFourierSelfDualAdelic.lean#L336-L355

import Mathlib
import Definitions.hex_61.hex_79.Def_Development_WeilBound_CoreStatements_ThetaDilations_BoundedA
import Definitions.hex_71.hex_cc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RealQuadraticFormLemma
import Definitions.hex_1e.hex_7d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SchurFunctionSmoothRightInvariant
import Definitions.hex_a9.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaussianFourierSelfDualAdelic
import Theorems.hex_29.hex_96.Thm_GlobalTheory_CompanionTheory_SW_Core_ThetaIntegral_thTerm_zero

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

theorem GlobalTheory.CompanionTheory.SW.Core0.thTerm_zero {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι F) (ρ : InfinitePlace F → (F →+* ℝ)) (P : InfinitePlace F → Matrix ι ι ℝ)
    (gf : Matrix ι ι (A F)) (gi : InfinitePlace F → Matrix ι ι ℝ) (a : ℕ) :
    thTerm B ρ P gf gi (indL a) (fun _ => Complex.I) 0 = 1 := by sorry
