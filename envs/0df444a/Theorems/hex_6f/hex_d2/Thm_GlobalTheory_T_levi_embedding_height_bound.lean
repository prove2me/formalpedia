-- Prove2me | Theorems.hex_6f.hex_d2.Thm_GlobalTheory_T_levi_embedding_height_bound
-- name    : GlobalTheory.T.levi_embedding_height_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T10:12:05.299624+00:00
-- url     : https://prove2.me/theorems/6fd2ef3a-eac4-589e-aba4-a595000c45a2
-- title:
--   T: levi embedding height bound
-- statement:
--   The T construction uses the levi embedding height bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviEmbeddingHeightBoundStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviEmbeddingHeightBoundStatement.lean#L6-L7

import Mathlib
import Definitions.hex_11.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviEmbeddingHeightBound
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
import Definitions.hex_41.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviEmbeddingHeightBoundStatement
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.levi_embedding_height_bound : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (r s : ℕ) (c : GL (Fin (r + s)) (Cinf E)), ∃ B : ℝ, 0 ≤ B ∧ ∀ y : GL (Fin r) (Cinf E), height (lev (Cinf E) r s (y, 1) * c) ≤ B * height y := by sorry
