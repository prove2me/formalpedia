-- Prove2me | Theorems.hex_78.hex_0c.Thm_GlobalTheory_CompanionTheory_OnlyStab_finrank_le_n
-- name    : GlobalTheory.CompanionTheory.OnlyStab.finrank_le_n
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:04:34.838143+00:00
-- url     : https://prove2.me/theorems/780c472e-6b82-5da7-9773-2081b1e461a2
-- title:
--   Only Stab: finrank le n
-- statement:
--   The Only Stab construction uses the finrank le n property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OnlyStableSubspaces.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OnlyStableSubspaces.lean#L20-L21

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_2a.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OnlyStableSubspaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OnlyStab
variable {K : Type} [Field K] {n : ℕ}

theorem GlobalTheory.CompanionTheory.OnlyStab.finrank_le_n (W : Submodule K (Fin n → K)) : Module.finrank K W ≤ n := by sorry
