-- Prove2me | Theorems.hex_bc.hex_a9.Thm_P2M_GlobalTheory_CompanionTheory_BZShell_SwapPair_contra_ind__swap_e6012199671b
-- name    : P2M_GlobalTheory_CompanionTheory_BZShell_SwapPair_contra_ind__swap_e6012199671b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:41:26.152401+00:00
-- url     : https://prove2.me/theorems/bca9b2de-6dac-5ce1-9d83-b1a420e740b3
-- title:
--   P2 M Global Theory Companion Theory BZShell Swap Pair contra ind  swap e6012199671b: P2 M Global Theory Companion Theory BZShell Swap Pair contra ind  swap e6012199671b
-- statement:
--   The P2 M Global Theory Companion Theory BZShell Swap Pair contra ind  swap e6012199671b construction uses the P2 M Global Theory Companion Theory BZShell Swap Pair contra ind  swap e6012199671b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvariantPairingSegmentProduct.lean#L16-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvariantPairingSegmentProduct.lean#L16-L29

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_44.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedCommuteOfIrreducible
import Definitions.hex_a7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestDerivativeOfProduct
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_e8.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingSegmentProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.CompanionTheory.BZSegComm GlobalTheory.CompanionTheory.BZShell
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.BZShell.SwapPair
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem P2M_GlobalTheory_CompanionTheory_BZShell_SwapPair_contra_ind__swap_e6012199671b {r t N : ℕ} (π₁ : Representation ℂ (GL (Fin r) k) V) (π₂ : Representation ℂ (GL (Fin t) k) W)
    (hs₁ : IsSmooth π₁) (hi₁ : π₁.IsIrreducible) (hs₂ : IsSmooth π₂) (hi₂ : π₂.IsIrreducible)
    (h : r + t = N) (h' : t + r = N) (hX : (ind₂ (stdSum h) (extTensor π₁ π₂)).IsIrreducible) :
    Nonempty ((contra (ind₂ (stdSum h) (extTensor π₁ π₂))).Equiv
      (ind₂ (stdSum h') (extTensor (contra π₂) (contra π₁)))) := by sorry

alias «GlobalTheory».«CompanionTheory».«BZShell».«SwapPair».«contra_ind₂_swap» := P2M_GlobalTheory_CompanionTheory_BZShell_SwapPair_contra_ind__swap_e6012199671b
