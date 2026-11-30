-- Prove2me | Theorems.hex_d9.hex_ce.Thm_GlobalTheory_T_exists_eigenvector_of_minpoly_root_hermitianPsi
-- name    : GlobalTheory.T.exists_eigenvector_of_minpoly_root_hermitianPsi
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:14:55.728425+00:00
-- url     : https://prove2.me/theorems/d9ceb0ed-f3d5-56d2-a3bb-7f77a2bb27c2
-- title:
--   T: exists eigenvector of minpoly root hermitian Psi
-- statement:
--   The T construction uses the exists eigenvector of minpoly root hermitian Psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEigenvectorOfMinpolyRootHermitianPsiStatement.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEigenvectorOfMinpolyRootHermitianPsiStatement.lean#L8-L10

import Mathlib
import Definitions.hex_53.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenvectorOfMinpolyRootHermitianPsi
import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenvectorOfMinpolyRootHermitianPsiStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_eigenvector_of_minpoly_root_hermitianPsi : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (P : Pair G) (v : InfinitePlace G.F) (w : ℂ),
    P.pol.eval₂ v.embedding w = 0 → ∃ x : Fin G.n → ℂ, x ≠ 0 ∧ G.psi v P.γ *ᵥ x = w • x := by sorry
