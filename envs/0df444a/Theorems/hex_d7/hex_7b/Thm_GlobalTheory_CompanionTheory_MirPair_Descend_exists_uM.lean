-- Prove2me | Theorems.hex_d7.hex_7b.Thm_GlobalTheory_CompanionTheory_MirPair_Descend_exists_uM
-- name    : GlobalTheory.CompanionTheory.MirPair.Descend.exists_uM
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:33:18.441582+00:00
-- url     : https://prove2.me/theorems/d77b1716-2365-5bdd-8d44-497993b77885
-- title:
--   Descend: exists u M
-- statement:
--   The Descend construction uses the exists u M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedInvariantPairingCharacter.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedInvariantPairingCharacter.lean#L14-L19

import Mathlib
import Definitions.hex_a6.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearGL
import Definitions.hex_8e.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedInvariantPairingCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZSeg GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.CompanionTheory.MirFourier GlobalTheory.CompanionTheory.BZOnto.PerpSmall ValuativeRel Zc
open scoped Topology
open GlobalTheory.CompanionTheory.MirPair
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirPair GlobalTheory.CompanionTheory.MirPair.Descend
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.MirPair.Descend.exists_uM (ψ : AddChar k Circle) (n : ℕ) (u : MirUin k (n + 1)) :
    ∃ y : Fin (n + 1) → k, (u : Mir k (n + 1)) = uM (n + 1) y ∧
      ((mirChar k ψ n u : ℂˣ) : ℂ) = ((ψ (y (Fin.last n)) : Circle) : ℂ) := by sorry
