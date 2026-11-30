-- Prove2me | Theorems.hex_7e.hex_ac.Thm_GlobalTheory_CompanionTheory_SwapRoot_cM_conj_out
-- name    : GlobalTheory.CompanionTheory.SwapRoot.cM_conj_out
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:21:36.021569+00:00
-- url     : https://prove2.me/theorems/7eac6812-6d85-42d6-be8c-d6d3dafdcd80
-- title:
--   Swap Root: c M conj out
-- statement:
--   The Swap Root construction uses the c M conj out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjTransposeAntidiagFixed.lean#L306-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjTransposeAntidiagFixed.lean#L306-L313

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

theorem GlobalTheory.CompanionTheory.SwapRoot.cM_conj_out {c : Fin 2 → Fin n} (P : Matrix (Fin 2) (Fin 2) L) {b d : Fin n}
    (h : (∀ p, b ≠ c p) ∨ ∀ p, d ≠ c p) : (cM L c * P * (cM L c)ᵀ) b d = 0 := by sorry
