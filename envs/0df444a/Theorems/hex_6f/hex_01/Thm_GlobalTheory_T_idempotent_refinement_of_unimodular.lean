-- Prove2me | Theorems.hex_6f.hex_01.Thm_GlobalTheory_T_idempotent_refinement_of_unimodular
-- name    : GlobalTheory.T.idempotent_refinement_of_unimodular
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:48:30.886831+00:00
-- url     : https://prove2.me/theorems/6f0128db-c45a-55de-a900-05d05bc15bd5
-- title:
--   T: idempotent refinement of unimodular
-- statement:
--   The T construction uses the idempotent refinement of unimodular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentRefinementOfUnimodularStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentRefinementOfUnimodularStatement.lean#L8-L9

import Mathlib
import Definitions.hex_00.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentRefinementOfUnimodular
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_58.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentRefinementOfUnimodularStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.idempotent_refinement_of_unimodular : ∀ {l : ℕ} [Fact l.Prime] (A : PAlg l), A.IsTest → ∀ {m : ℕ} (s : Fin m → A.U), Ideal.span (Set.range s) = ⊤ → ∃ e : Fin m → A.A, (∀ k, IsIdempotentElem (e k)) ∧ Ideal.span (Set.range e) = ⊤ ∧ ∀ k, A.sharp (e k) ∈ Ideal.span {s k} := by sorry
