-- Prove2me | Theorems.hex_9c.hex_1f.Thm_P2M_GlobalTheory_CompanionTheory_SwapRoot_v_eq_exp__77441c283c38
-- name    : P2M_GlobalTheory_CompanionTheory_SwapRoot_v_eq_exp__77441c283c38
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:19:48.976051+00:00
-- url     : https://prove2.me/theorems/9c1f6f8b-a877-5699-872f-4991514fe49c
-- title:
--   P2 M Global Theory Companion Theory Swap Root v eq exp  77441c283c38: P2 M Global Theory Companion Theory Swap Root v eq exp  77441c283c38
-- statement:
--   The P2 M Global Theory Companion Theory Swap Root v eq exp  77441c283c38 construction uses the P2 M Global Theory Companion Theory Swap Root v eq exp  77441c283c38 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjTransposeAntidiagFixed.lean#L355-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjTransposeAntidiagFixed.lean#L355-L360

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

theorem P2M_GlobalTheory_CompanionTheory_SwapRoot_v_eq_exp__77441c283c38 {x : L} (hx : x ≠ 0) : Valued.v x = WithZero.exp (-ordL x) := by sorry

alias «GlobalTheory».«CompanionTheory».«SwapRoot».«v_eq_exp'» := P2M_GlobalTheory_CompanionTheory_SwapRoot_v_eq_exp__77441c283c38
