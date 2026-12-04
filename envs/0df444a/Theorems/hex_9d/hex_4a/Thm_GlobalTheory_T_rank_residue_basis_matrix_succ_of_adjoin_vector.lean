-- Prove2me | Theorems.hex_9d.hex_4a.Thm_GlobalTheory_T_rank_residue_basis_matrix_succ_of_adjoin_vector
-- name    : GlobalTheory.T.rank_residue_basis_matrix_succ_of_adjoin_vector
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:30:57.057551+00:00
-- url     : https://prove2.me/theorems/9d4abaf0-dca2-5c59-a3a7-ffd29e3fc3d6
-- title:
--   T: rank residue basis matrix succ of adjoin vector
-- statement:
--   The T construction uses the rank residue basis matrix succ of adjoin vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankResidueBasisMatrixSuccOfAdjoinVectorStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankResidueBasisMatrixSuccOfAdjoinVectorStatement.lean#L7-L8

import Mathlib
import Definitions.hex_9d.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankResidueBasisMatrixSuccOfAdjoinVector
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_62.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankResidueBasisMatrixSuccOfAdjoinVectorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing GlobalTheory.WachPlace
open Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rank_residue_basis_matrix_succ_of_adjoin_vector : ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (n : ℕ) (ϖ : O) (Ac As : Matrix (Fin n) (Fin n) O) (x : Fin n → O), Irreducible ϖ → (∀ y : Fin n → O, ∃ u, Ac *ᵥ u = fun a => ϖ * y a) → (∀ w, ∃ u c, As *ᵥ w = Ac *ᵥ u + fun a => c * x a) → (∃ w, As *ᵥ w = x) → (∀ u, ∃ w, As *ᵥ w = Ac *ᵥ u) → (¬ ∃ u, Ac *ᵥ u = x) → (As.map (residue O)).rank = (Ac.map (residue O)).rank + 1 := by sorry
