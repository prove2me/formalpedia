-- Prove2me | Theorems.hex_5b.hex_96.Thm_GlobalTheory_CompanionTheory_BZShell_SwapPair_exists_form_of_equiv_contra
-- name    : GlobalTheory.CompanionTheory.BZShell.SwapPair.exists_form_of_equiv_contra
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:42:33.828135+00:00
-- url     : https://prove2.me/theorems/5b9676f8-ac2c-5024-a23b-dbe3d3f56520
-- title:
--   Swap Pair: exists form of equiv contra
-- statement:
--   The Swap Pair construction uses the exists form of equiv contra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvariantPairingSegmentProduct.lean#L72-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvariantPairingSegmentProduct.lean#L72-L84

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

theorem GlobalTheory.CompanionTheory.BZShell.SwapPair.exists_form_of_equiv_contra {N : ℕ} (A : Representation ℂ (GL (Fin N) k) V) (hs : IsSmooth A)
    (C : Representation ℂ (GL (Fin N) k) W) (E : C.Equiv (contra A)) :
    ∃ B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ, (∀ g v v', B (A g v) (C g v') = B v v') ∧ ∀ v, v ≠ 0 → ∃ v', B v v' ≠ 0 := by sorry
