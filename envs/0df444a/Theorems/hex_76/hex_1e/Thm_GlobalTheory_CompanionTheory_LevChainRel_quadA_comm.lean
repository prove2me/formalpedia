-- Prove2me | Theorems.hex_76.hex_1e.Thm_GlobalTheory_CompanionTheory_LevChainRel_quadA_comm
-- name    : GlobalTheory.CompanionTheory.LevChainRel.quadA_comm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:55:09.964464+00:00
-- url     : https://prove2.me/theorems/761ecb6b-2a6b-5da3-8dbc-def506ab5864
-- title:
--   Lev Chain Rel: quad A comm
-- statement:
--   The Lev Chain Rel construction uses the quad A comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L83-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L83-L93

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
variable {L R : Type*} [Fintype L] [DecidableEq L] [Ring R] [Algebra ℂ R]

theorem GlobalTheory.CompanionTheory.LevChainRel.quadA_comm (u : L → L → R)
    (hu : ∀ k l k' l', u k l * u k' l' - u k' l' * u k l = (if l = k' then u k l' else 0) - (if l' = k then u k' l else 0))
    (M N : L → L → ℂ) :
    quadA u M * quadA u N - quadA u N * quadA u M =
      quadA u (fun l k => ∑ j, N l j * M j k - ∑ j, M l j * N j k) := by sorry
