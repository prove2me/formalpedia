-- Prove2me | Theorems.hex_82.hex_2e.Thm_GlobalTheory_T_subquotient_nontrivial_exists_mem
-- name    : GlobalTheory.T.subquotient_nontrivial_exists_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:00:53.918234+00:00
-- url     : https://prove2.me/theorems/822e94df-c17c-5451-bae7-4c7acb0dee9d
-- title:
--   T: subquotient nontrivial exists mem
-- statement:
--   The T construction uses the subquotient nontrivial exists mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubquotientNontrivialExistsMemStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubquotientNontrivialExistsMemStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f7.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientNontrivialExistsMem
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_10.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientNontrivialExistsMemStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.subquotient_nontrivial_exists_mem : ∀ {M W X : Type} [Group M] [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X] (ρ : Representation ℂ M W) (σ : Representation ℂ M X) (S T : Subrepresentation ρ), Nonempty ((subQuot S T).Equiv σ) → Nontrivial X → ∃ s ∈ S.toSubmodule, s ∉ T.toSubmodule := by sorry
