-- Prove2me | Theorems.hex_c8.hex_c3.Thm_GlobalTheory_T_nonempty_equiv_subQuot_of_not_le_sup
-- name    : GlobalTheory.T.nonempty_equiv_subQuot_of_not_le_sup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:20:53.925704+00:00
-- url     : https://prove2.me/theorems/c8c36db1-8a6f-5425-a2db-d7f0d2232acc
-- title:
--   T: nonempty equiv sub Quot of not le sup
-- statement:
--   The T construction uses the nonempty equiv sub Quot of not le sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwoGenericSubquotientsImpossibleStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwoGenericSubquotientsImpossibleStatement.lean#L12-L13

import Mathlib
import Definitions.hex_e8.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwoGenericSubquotientsImpossible
import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_05.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InfNotInCodimOneSubmoduleStatement
import Definitions.hex_11.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientEquivOfSupEqStatement
import Definitions.hex_c7.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupEqOfIrreducibleSubquotientStatement
import Definitions.hex_a2.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSubquotientsEquivOfNotLeStatement
import Definitions.hex_8a.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwoGenericSubquotientsImpossibleStatement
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

theorem GlobalTheory.T.nonempty_equiv_subQuot_of_not_le_sup : ∀ {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (T : Submodule ℂ V), Module.rank ℂ (V ⧸ T) ≤ 1 → (∀ X Y : Subrepresentation ρ, (X ⊔ Y).toSubmodule ⊓ T ≤ X.toSubmodule ⊓ T ⊔ Y.toSubmodule ⊓ T) → ∀ A B C D : Subrepresentation ρ, B ≤ A → D ≤ C → (subQuot A B).IsIrreducible → (subQuot C D).IsIrreducible → ¬ A.toSubmodule ≤ B.toSubmodule ⊔ T → ¬ C.toSubmodule ≤ D.toSubmodule ⊔ T → Nonempty ((subQuot A B).Equiv (subQuot C D)) := by sorry
