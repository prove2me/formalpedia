-- Prove2me | Theorems.hex_da.hex_3b.Thm_GlobalTheory_CompanionTheory_FinRep_isIrr_leftRep
-- name    : GlobalTheory.CompanionTheory.FinRep.isIrr_leftRep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T11:41:43.854065+00:00
-- url     : https://prove2.me/theorems/da3bfd41-fd63-408e-bbe7-eac6909f20a1
-- title:
--   Fin Rep: is Irr left Rep
-- statement:
--   The Fin Rep construction uses the is Irr left Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SeparableIrreducible.lean#L41-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SeparableIrreducible.lean#L41-L64

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_db.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimpleIffIrreducibleStatement
import Definitions.hex_63.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeparableIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory ReciprocityTheory.Ty.Fin
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinRep
variable {Γ : Type} [Group Γ] [Fintype Γ]

theorem GlobalTheory.CompanionTheory.FinRep.isIrr_leftRep (N : Submodule (MonoidAlgebra ℂ Γ) (MonoidAlgebra ℂ Γ))
    [IsSimpleModule (MonoidAlgebra ℂ Γ) N] : IsIrr (leftRep N) := by sorry
