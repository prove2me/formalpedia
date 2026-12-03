-- Prove2me | Theorems.hex_bd.hex_71.Thm_GlobalTheory_CompanionTheory_SwapInt_integrable_of_isAdm
-- name    : GlobalTheory.CompanionTheory.SwapInt.integrable_of_isAdm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T00:53:59.587399+00:00
-- url     : https://prove2.me/theorems/bd71a897-5c3b-5acb-8744-4d879554fd63
-- title:
--   Swap Int: integrable of is Adm
-- statement:
--   The Swap Int construction uses the integrable of is Adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsAdmissibleLinearFunctional.lean#L185-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsAdmissibleLinearFunctional.lean#L185-L206

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
import Definitions.hex_db.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCompactSecondCountable
import Definitions.hex_10.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdmissibleLinearFunctional
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real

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

theorem GlobalTheory.CompanionTheory.SwapInt.integrable_of_isAdm (h : IsUnramInv ϖ σ q) (μ : Measure L) [μ.IsAddHaarMeasure]
    (hμ : μ.real (ordBall L 0) = 1) {w : ℂ} (hw : ‖w‖ * (q : ℝ) ^ 2 < 1) {F : L → ℂ} (hF : IsAdm w F) :
    Integrable F μ := by sorry
