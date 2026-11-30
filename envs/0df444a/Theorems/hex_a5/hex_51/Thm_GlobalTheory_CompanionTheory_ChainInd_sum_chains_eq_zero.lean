-- Prove2me | Theorems.hex_a5.hex_51.Thm_GlobalTheory_CompanionTheory_ChainInd_sum_chains_eq_zero
-- name    : GlobalTheory.CompanionTheory.ChainInd.sum_chains_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:52:48.512056+00:00
-- url     : https://prove2.me/theorems/a5510e27-3a8d-5cb6-b017-b548de8e0e23
-- title:
--   Chain Ind: sum chains eq zero
-- statement:
--   The Chain Ind construction uses the sum chains eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightIndicator.lean#L38-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightIndicator.lean#L38-L160

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_f8.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightIndicator
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChainInd
variable {V : Type} [Fintype V] [DecidableEq V]

theorem GlobalTheory.CompanionTheory.ChainInd.sum_chains_eq_zero (R : V → V → Prop) (hr : ∀ x, R x x) (ht : ∀ x y z, R x y → R y z → R x z)
    (A : V → Prop) (es : V) (hes : A es) (mt : V → V) (h1 : ∀ e, R (mt e) e) (h2 : ∀ e, R (mt e) es)
    (h3 : ∀ x e, R x e → R x es → R x (mt e)) (h4 : ∀ e, A e → A (mt e))
    [DecidablePred fun s : Finset V => IsChain R (↑s : Set V) ∧ ∀ e ∈ s, A e] :
    ∑ s ∈ (Finset.univ : Finset (Finset V)).filter
      (fun s : Finset V => IsChain R (↑s : Set V) ∧ ∀ e ∈ s, A e), (-1 : ℝ) ^ s.card = 0 := by sorry
