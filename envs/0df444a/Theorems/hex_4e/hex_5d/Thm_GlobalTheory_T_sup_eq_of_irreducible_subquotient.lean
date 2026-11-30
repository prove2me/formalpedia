-- Prove2me | Theorems.hex_4e.hex_5d.Thm_GlobalTheory_T_sup_eq_of_irreducible_subquotient
-- name    : GlobalTheory.T.sup_eq_of_irreducible_subquotient
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:57:47.606733+00:00
-- url     : https://prove2.me/theorems/4e5d1259-e52a-5900-993e-62609403a391
-- title:
--   T: sup eq of irreducible subquotient
-- statement:
--   The T construction uses the sup eq of irreducible subquotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SupEqOfIrreducibleSubquotientStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SupEqOfIrreducibleSubquotientStatement.lean#L8-L9

import Mathlib
import Definitions.hex_7e.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupEqOfIrreducibleSubquotient
import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_c7.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupEqOfIrreducibleSubquotientStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sup_eq_of_irreducible_subquotient : ∀ {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (A B E : Subrepresentation ρ), B ≤ A → (subQuot A B).IsIrreducible → E ≤ A → ¬ E ≤ B → E ⊔ B = A := by sorry
