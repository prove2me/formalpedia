-- Prove2me | Theorems.hex_7d.hex_12.Thm_GlobalTheory_CompanionTheory_LevChainRel_liftL_commute_adLL
-- name    : GlobalTheory.CompanionTheory.LevChainRel.liftL_commute_adLL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:55:06.974454+00:00
-- url     : https://prove2.me/theorems/7d12164d-0ace-5624-b9ff-08ff8a0fc3bf
-- title:
--   Lev Chain Rel: lift L commute ad LL
-- statement:
--   The Lev Chain Rel construction uses the lift L commute ad LL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L239-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L239-L249

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_25.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviRelationsReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PositivityTheory.RgBcC.RealD
open GlobalTheory.CompanionTheory.LvChain
open Formalism.REAL (GlRel)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevChainRel
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.LevChainRel.liftL_commute_adLL (T : Module.End ℂ V) (lev : Fin n → ℕ) (s : Bool) (p q : Fin n) :
    Commute (liftL n T : Module.End ℂ (Cq n V)) (adLL lev s p q) := by sorry
