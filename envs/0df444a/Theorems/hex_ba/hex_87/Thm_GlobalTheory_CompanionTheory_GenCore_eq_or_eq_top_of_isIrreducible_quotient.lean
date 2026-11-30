-- Prove2me | Theorems.hex_ba.hex_87.Thm_GlobalTheory_CompanionTheory_GenCore_eq_or_eq_top_of_isIrreducible_quotient
-- name    : GlobalTheory.CompanionTheory.GenCore.eq_or_eq_top_of_isIrreducible_quotient
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:45:22.937998+00:00
-- url     : https://prove2.me/theorems/ba87f4b5-f962-5337-bdba-dee44f3a75c5
-- title:
--   Gen Core: eq or eq top of is Irreducible quotient
-- statement:
--   The Gen Core construction uses the eq or eq top of is Irreducible quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IrreducibleSubquotientsEquivOfNotLe.lean#L18-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IrreducibleSubquotientsEquivOfNotLe.lean#L18-L50

import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_f6.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSubquotientsEquivOfNotLe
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
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.GenCore.eq_or_eq_top_of_isIrreducible_quotient {W : Type} [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ G W) (P : Submodule ℂ W) (hP : ∀ g, P ≤ P.comap (σ g))
    (hirr : (σ.quotient P hP).IsIrreducible) (M : Submodule ℂ W)
    (hM : ∀ g, M ≤ M.comap (σ g)) (hPM : P ≤ M) : M = P ∨ M = ⊤ := by sorry
