-- Prove2me | Theorems.hex_b8.hex_40.Thm_GlobalTheory_CompanionTheory_SwapRoot_cM_conj_apply
-- name    : GlobalTheory.CompanionTheory.SwapRoot.cM_conj_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:16:40.3353+00:00
-- url     : https://prove2.me/theorems/b840dbf3-8c13-5f62-9046-85d44c05f388
-- title:
--   Swap Root: c M conj apply
-- statement:
--   The Swap Root construction uses the c M conj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjTransposeAntidiagFixed.lean#L284-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjTransposeAntidiagFixed.lean#L284-L289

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

theorem GlobalTheory.CompanionTheory.SwapRoot.cM_conj_apply (c : Fin 2 → Fin n) (P : Matrix (Fin 2) (Fin 2) L) (b d : Fin n) :
    (cM L c * P * (cM L c)ᵀ) b d = ∑ p, ∑ r, if b = c p ∧ d = c r then P p r else 0 := by sorry
