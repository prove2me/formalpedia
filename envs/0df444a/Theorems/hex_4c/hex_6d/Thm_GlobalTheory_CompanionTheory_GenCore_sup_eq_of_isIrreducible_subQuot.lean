-- Prove2me | Theorems.hex_4c.hex_6d.Thm_GlobalTheory_CompanionTheory_GenCore_sup_eq_of_isIrreducible_subQuot
-- name    : GlobalTheory.CompanionTheory.GenCore.sup_eq_of_isIrreducible_subQuot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:44:05.700521+00:00
-- url     : https://prove2.me/theorems/4c6d3319-3050-5cf7-ade0-9c14692e5f77
-- title:
--   Gen Core: sup eq of is Irreducible sub Quot
-- statement:
--   The Gen Core construction uses the sup eq of is Irreducible sub Quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SupEqOfIrreducibleSubquotient.lean#L8-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SupEqOfIrreducibleSubquotient.lean#L8-L60

import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_7e.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupEqOfIrreducibleSubquotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.RgGu
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GenCore

theorem GlobalTheory.CompanionTheory.GenCore.sup_eq_of_isIrreducible_subQuot :
    ∀ {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
      (A B E : Subrepresentation ρ), B ≤ A → (subQuot A B).IsIrreducible → E ≤ A → ¬ E ≤ B →
      E ⊔ B = A := by sorry
