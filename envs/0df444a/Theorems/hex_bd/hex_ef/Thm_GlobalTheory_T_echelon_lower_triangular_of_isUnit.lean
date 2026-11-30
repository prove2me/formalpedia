-- Prove2me | Theorems.hex_bd.hex_ef.Thm_GlobalTheory_T_echelon_lower_triangular_of_isUnit
-- name    : GlobalTheory.T.echelon_lower_triangular_of_isUnit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:18:16.757852+00:00
-- url     : https://prove2.me/theorems/bdef7c4c-b299-493d-9476-19886d5b84c1
-- title:
--   T: echelon lower triangular of is Unit
-- statement:
--   The T construction uses the echelon lower triangular of is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EchelonLowerTriangularOfIsUnitStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EchelonLowerTriangularOfIsUnitStatement.lean#L5-L6

import Mathlib
import Definitions.hex_db.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EchelonLowerTriangularOfIsUnit
import Mathlib
import Definitions.hex_5a.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EchelonLowerTriangularOfIsUnitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.echelon_lower_triangular_of_isUnit : ∀ {K : Type} [Field K] (m : ℕ) (M : Matrix (Fin m) (Fin m) K), IsUnit M → ∃ (g : Matrix (Fin m) (Fin m) K) (s : Fin (m.choose 2) → K), IsUnit g ∧ g.transpose.BlockTriangular id ∧ ∀ i j, (g * M) i j = 0 ∨ (g * M) i j = 1 ∨ (g * M) i j ∈ Set.range s := by sorry
