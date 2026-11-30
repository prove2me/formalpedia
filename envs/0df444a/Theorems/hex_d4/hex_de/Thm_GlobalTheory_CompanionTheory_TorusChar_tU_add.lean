-- Prove2me | Theorems.hex_d4.hex_de.Thm_GlobalTheory_CompanionTheory_TorusChar_tU_add
-- name    : GlobalTheory.CompanionTheory.TorusChar.tU_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:26:28.619737+00:00
-- url     : https://prove2.me/theorems/d4dea27a-0120-54a6-858b-c6a998d3f4df
-- title:
--   Torus Char: t U add
-- statement:
--   The Torus Char construction uses the t U add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryCharacterFacts.lean#L161-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryCharacterFacts.lean#L161-L167

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_cb.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryCharacterFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusChar
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
variable {σ : L →+* L} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.TorusChar.tU_add {ϖ : L} (h0 : ϖ ≠ 0) (hσ : σ ϖ = ϖ) (a b : Fin (n / 2) → ℤ) :
    (tU h0 hσ n (a + b) : GU σ n) = tU h0 hσ n a * tU h0 hσ n b := by sorry
