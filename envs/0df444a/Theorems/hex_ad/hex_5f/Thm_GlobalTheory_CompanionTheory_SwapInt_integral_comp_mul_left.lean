-- Prove2me | Theorems.hex_ad.hex_5f.Thm_GlobalTheory_CompanionTheory_SwapInt_integral_comp_mul_left
-- name    : GlobalTheory.CompanionTheory.SwapInt.integral_comp_mul_left
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T00:53:54.600522+00:00
-- url     : https://prove2.me/theorems/ad5f7a70-758a-5cb8-a902-49c6ad77bcc0
-- title:
--   Swap Int: integral comp mul left
-- statement:
--   The Swap Int construction uses the integral comp mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsAdmissibleLinearFunctional.lean#L123-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsAdmissibleLinearFunctional.lean#L123-L137

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
import Definitions.hex_db.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCompactSecondCountable
import Definitions.hex_10.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdmissibleLinearFunctional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SwapRoot MeasureTheory
open GlobalTheory.BorelUMod GlobalTheory.BorelUMod.UpLatIndex GlobalTheory.LineUMod
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwapInt
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
variable [CompleteSpace L] [LocallyCompactSpace L] [SecondCountableTopology L]
  [MeasurableSpace L] [BorelSpace L] {ϖ : L} {σ : L →+* L} {q : ℕ}

theorem GlobalTheory.CompanionTheory.SwapInt.integral_comp_mul_left (h : IsUnramInv ϖ σ q) (μ : Measure L) [μ.IsAddHaarMeasure] [μ.Regular]
    (F : L → ℂ) {c : L} (hc : c ≠ 0) :
    ∫ x, F (c * x) ∂μ = (q : ℂ) ^ (2 * ordL c) * ∫ x, F x ∂μ := by sorry
