-- Prove2me | Theorems.hex_a4.hex_59.Thm_GlobalTheory_T_subquotient_of_non_nilpotent_variant
-- name    : GlobalTheory.T.subquotient_of_non_nilpotent_variant
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:50:54.240132+00:00
-- url     : https://prove2.me/theorems/a459852d-b933-5222-a677-7d6f43d3fdaa
-- title:
--   T: subquotient of non nilpotent variant
-- statement:
--   The T construction uses the subquotient of non nilpotent variant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubquotientOfNonNilpotentVariantStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubquotientOfNonNilpotentVariantStatement.lean#L6-L7

import Mathlib
import Definitions.hex_8b.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientOfNonNilpotentVariant
import Definitions.hex_9b.hex_30.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SubOfEig
import Definitions.hex_f4.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientOfNonNilpotentVariantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SmGL GlobalTheory.PRep PositivityTheory.Rg.BcN.F2
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.subquotient_of_non_nilpotent_variant : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (ι : Type) [Fintype ι] [DecidableEq ι], SubOfNonNil' F ι := by sorry
