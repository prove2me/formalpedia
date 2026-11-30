-- Prove2me | Theorems.hex_c0.hex_58.Thm_GlobalTheory_CompanionTheory_SwapRoot_chi_borel_mul
-- name    : GlobalTheory.CompanionTheory.SwapRoot.chi_borel_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:20:44.952363+00:00
-- url     : https://prove2.me/theorems/c0588c6d-7d10-5728-90ee-f68656147c00
-- title:
--   Swap Root: chi borel mul
-- statement:
--   The Swap Root construction uses the chi borel mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjTransposeAntidiagFixed.lean#L376-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjTransposeAntidiagFixed.lean#L376-L378

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwapRoot
variable {L : Type} [Field L] {n : ℕ}
variable [Valued L (WithZero (Multiplicative ℤ))]
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ} {ϖ : L} {σ : L →+* L} {q : ℕ}

theorem GlobalTheory.CompanionTheory.SwapRoot.chi_borel_mul (hq : (q : ℂ) ≠ 0) (χ : Fin (n / 2) → ℂˣ) (b c : GU σ n) (hb : IsBorelU b) (hc : IsBorelU c) :
    chiDeltaU q (fun k => (χ k : ℂ)) (b * c) = chiDeltaU q (fun k => (χ k : ℂ)) b * chiDeltaU q (fun k => (χ k : ℂ)) c := by sorry
