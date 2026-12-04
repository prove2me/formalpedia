-- Prove2me | Theorems.hex_76.hex_9b.Thm_GlobalTheory_CompanionTheory_AnBoot_bnd_add
-- name    : GlobalTheory.CompanionTheory.AnBoot.bnd_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:37:10.997412+00:00
-- url     : https://prove2.me/theorems/769b5d96-a657-58c1-9e38-62af5f104813
-- title:
--   An Boot: bnd add
-- statement:
--   The An Boot construction uses the bnd add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UpdateLeUpdate.lean#L50-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UpdateLeUpdate.lean#L50-L62

import Mathlib
import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_d2.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UpdateLeUpdate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
open PositivityTheory.Rg.Rs.An
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AnBoot
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem GlobalTheory.CompanionTheory.AnBoot.bnd_add {f g : AdelicGLn.AdelicGL K n → ℂ} {m : ℕ → ℝ} (hf : Bnd f m) (hg : Bnd g m) :
    Bnd (fun y => f y + g y) m := by sorry
