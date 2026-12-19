-- Prove2me | Theorems.hex_58.hex_de.Thm_P2M_GlobalTheory_CompanionTheory_BZShell_SwapPair_ind__contra_of_equiv_3feef8f7ba85
-- name    : P2M_GlobalTheory_CompanionTheory_BZShell_SwapPair_ind__contra_of_equiv_3feef8f7ba85
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:41:59.164393+00:00
-- url     : https://prove2.me/theorems/58de948b-d577-5c9d-9f17-1b1672cae1c3
-- title:
--   P2 M Global Theory Companion Theory BZShell Swap Pair ind  contra of equiv 3feef8f7ba85: P2 M Global Theory Companion Theory BZShell Swap Pair ind  contra of equiv 3feef8f7ba85
-- statement:
--   The P2 M Global Theory Companion Theory BZShell Swap Pair ind  contra of equiv 3feef8f7ba85 construction uses the P2 M Global Theory Companion Theory BZShell Swap Pair ind  contra of equiv 3feef8f7ba85 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvariantPairingSegmentProduct.lean#L55-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvariantPairingSegmentProduct.lean#L55-L62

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

theorem P2M_GlobalTheory_CompanionTheory_BZShell_SwapPair_ind__contra_of_equiv_3feef8f7ba85 (x y : IrrGL k) {N : ℕ} (h : x.1 + y.1 = N)
    (π₁ : Representation ℂ (GL (Fin x.1) k) V) (π₂ : Representation ℂ (GL (Fin y.1) k) W)
    (φ₁ : π₁.Equiv x.rep) (φ₂ : π₂.Equiv y.rep) :
    Nonempty ((ind₂ (stdSum h) (extTensor (contra π₁) (contra π₂))).Equiv
      (contra (ind₂ (stdSum h) (extTensor π₁ π₂)))) := by sorry

alias «GlobalTheory».«CompanionTheory».«BZShell».«SwapPair».«ind₂_contra_of_equiv» := P2M_GlobalTheory_CompanionTheory_BZShell_SwapPair_ind__contra_of_equiv_3feef8f7ba85
