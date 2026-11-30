-- Prove2me | Theorems.hex_52.hex_4a.Thm_P2M_GlobalTheory_CompanionTheory_InertDoubling_cT_add__39925ac7f366
-- name    : P2M_GlobalTheory_CompanionTheory_InertDoubling_cT_add__39925ac7f366
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T00:04:12.657265+00:00
-- url     : https://prove2.me/theorems/524a9feb-38c6-4366-b2d3-32456852e7e2
-- title:
--   P2 M Global Theory Companion Theory Inert Doubling c T add  39925ac7f366: P2 M Global Theory Companion Theory Inert Doubling c T add  39925ac7f366
-- statement:
--   The P2 M Global Theory Companion Theory Inert Doubling c T add  39925ac7f366 construction uses the P2 M Global Theory Companion Theory Inert Doubling c T add  39925ac7f366 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/CompletionExists.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/CompletionExists.lean#L41-L42

import Mathlib
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_72.hex_62.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_CompletionExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG Matrix GlobalTheory.InertZeta GlobalTheory.Doubling GlobalTheory.SatakeWeyl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InertDoubling
variable {L : Type} [Field L] {σ : L →+* L} {m p : Type}

theorem P2M_GlobalTheory_CompanionTheory_InertDoubling_cT_add__39925ac7f366 (M N : Matrix m p L) : cT σ (M + N) = cT σ M + cT σ N := by sorry

alias «GlobalTheory».«CompanionTheory».«InertDoubling».«cT_add'» := P2M_GlobalTheory_CompanionTheory_InertDoubling_cT_add__39925ac7f366
