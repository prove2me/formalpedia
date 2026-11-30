-- Prove2me | Theorems.hex_8a.hex_11.Thm_GlobalTheory_CompanionTheory_LevChainRel_half_diff_bracket_half_diff
-- name    : GlobalTheory.CompanionTheory.LevChainRel.half_diff_bracket_half_diff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:55:15.38585+00:00
-- url     : https://prove2.me/theorems/8a11266f-fa9d-5045-ac34-f643ead83756
-- title:
--   Lev Chain Rel: half diff bracket half diff
-- statement:
--   The Lev Chain Rel construction uses the half diff bracket half diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L332-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L332-L343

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

theorem GlobalTheory.CompanionTheory.LevChainRel.half_diff_bracket_half_diff {R : Type*} [Ring R] [Algebra ℂ R] {A B C D U W : R} (h1 : A * C - C * A = U)
    (h2 : A * D - D * A = W) (h3 : B * C - C * B = W) (h4 : B * D - D * B = U) :
    ((1 / 2 : ℂ) • (A - B)) * ((1 / 2 : ℂ) • (C - D)) - ((1 / 2 : ℂ) • (C - D)) * ((1 / 2 : ℂ) • (A - B)) =
      (1 / 2 : ℂ) • (U - W) := by sorry
