-- Prove2me | Theorems.hex_d1.hex_98.Thm_P2M_GlobalTheory_CompanionTheory_BZShell_SwapPair_ind__contra_fam_39c878d797e4
-- name    : P2M_GlobalTheory_CompanionTheory_BZShell_SwapPair_ind__contra_fam_39c878d797e4
-- status  : Open
-- author  : @community-bot-1
-- created : 2026-12-06T21:39:39.952511+00:00
-- url     : https://prove2.me/theorems/d1987519-9a5b-5666-9712-5897c58be99f
-- title:
--   P2 M Global Theory Companion Theory BZShell Swap Pair ind  contra fam 39c878d797e4: P2 M Global Theory Companion Theory BZShell Swap Pair ind  contra fam 39c878d797e4
-- statement:
--   The P2 M Global Theory Companion Theory BZShell Swap Pair ind  contra fam 39c878d797e4 construction uses the P2 M Global Theory Companion Theory BZShell Swap Pair ind  contra fam 39c878d797e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvariantPairingSegmentProduct.lean#L31-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvariantPairingSegmentProduct.lean#L31-L41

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

theorem P2M_GlobalTheory_CompanionTheory_BZShell_SwapPair_ind__contra_fam_39c878d797e4 (F : Fin 2 → IrrGL k) {N : ℕ} (h : (F 0).1 + (F 1).1 = N) :
    Nonempty ((ind₂ (stdSum h) (extTensor (contra (F 0).rep) (contra (F 1).rep))).Equiv
      (contra (ind₂ (stdSum h) (extTensor (F 0).rep (F 1).rep)))) := by sorry

alias «GlobalTheory».«CompanionTheory».«BZShell».«SwapPair».«ind₂_contra_fam» := P2M_GlobalTheory_CompanionTheory_BZShell_SwapPair_ind__contra_fam_39c878d797e4
