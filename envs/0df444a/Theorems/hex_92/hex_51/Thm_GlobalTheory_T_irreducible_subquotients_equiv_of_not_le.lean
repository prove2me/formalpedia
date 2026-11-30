-- Prove2me | Theorems.hex_92.hex_51.Thm_GlobalTheory_T_irreducible_subquotients_equiv_of_not_le
-- name    : GlobalTheory.T.irreducible_subquotients_equiv_of_not_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:57:38.155506+00:00
-- url     : https://prove2.me/theorems/9251dc15-e1ca-5c0c-9380-2c1ea63167d0
-- title:
--   T: irreducible subquotients equiv of not le
-- statement:
--   The T construction uses the irreducible subquotients equiv of not le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IrreducibleSubquotientsEquivOfNotLeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IrreducibleSubquotientsEquivOfNotLeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_f6.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSubquotientsEquivOfNotLe
import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_a2.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSubquotientsEquivOfNotLeStatement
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

theorem GlobalTheory.T.irreducible_subquotients_equiv_of_not_le : ∀ {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (E K L : Subrepresentation ρ), (subQuot E K).IsIrreducible → (subQuot E L).IsIrreducible → ¬ E ≤ E ⊓ K ⊔ E ⊓ L → Nonempty ((subQuot E K).Equiv (subQuot E L)) := by sorry
