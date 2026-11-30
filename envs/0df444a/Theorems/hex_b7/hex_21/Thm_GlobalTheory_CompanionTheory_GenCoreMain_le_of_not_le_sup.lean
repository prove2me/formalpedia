-- Prove2me | Theorems.hex_b7.hex_21.Thm_GlobalTheory_CompanionTheory_GenCoreMain_le_of_not_le_sup
-- name    : GlobalTheory.CompanionTheory.GenCoreMain.le_of_not_le_sup
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:09:35.034313+00:00
-- url     : https://prove2.me/theorems/b7219350-d75e-532f-901b-033acb8e5722
-- title:
--   Gen Core Main: le of not le sup
-- statement:
--   The Gen Core Main construction uses the le of not le sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwoGenericSubquotientsImpossible.lean#L12-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwoGenericSubquotientsImpossible.lean#L12-L32

import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_05.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InfNotInCodimOneSubmoduleStatement
import Definitions.hex_11.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientEquivOfSupEqStatement
import Definitions.hex_c7.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupEqOfIrreducibleSubquotientStatement
import Definitions.hex_a2.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSubquotientsEquivOfNotLeStatement
import Definitions.hex_e8.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwoGenericSubquotientsImpossible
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GenCoreMain

theorem GlobalTheory.CompanionTheory.GenCoreMain.le_of_not_le_sup {V : Type} [AddCommGroup V] [Module ℂ V] (T A B : Submodule ℂ V)
    (hT : Module.rank ℂ (V ⧸ T) ≤ 1) (hA : ¬ A ≤ B ⊔ T) : B ≤ T := by sorry
