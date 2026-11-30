-- Prove2me | Theorems.hex_9c.hex_c2.Thm_GlobalTheory_T_exists_mulPow_fibreRank_eq_pDivGroup
-- name    : GlobalTheory.T.exists_mulPow_fibreRank_eq_pDivGroup
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:03:45.042531+00:00
-- url     : https://prove2.me/theorems/9cc25ed5-2a8a-407a-ad4c-89fc5a4ef707
-- title:
--   T: exists mul Pow fibre Rank eq p Div Group
-- statement:
--   The T construction uses the exists mul Pow fibre Rank eq p Div Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMulPowFibreRankEqPDivGroupStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMulPowFibreRankEqPDivGroupStatement.lean#L8-L9

import Mathlib
import Definitions.hex_01.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulPowFibreRankEqPDivGroup
import Definitions.hex_64.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRetractionMulP
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_f6.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulPowFibreRankEqPDivGroupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Coalgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.HTPair
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_mulPow_fibreRank_eq_pDivGroup : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] (G : PDivGroup p O) (k m : ℕ), ∃ (r : G.A (k + m) →ₐc[O] G.A k) (μ : G.A k →ₐc[O] G.A (k + m)), Function.Surjective r ∧ RingHom.ker r = torsionIdeal O (G.A (k + m)) (p ^ k) ∧ (∀ a, μ (r a) = mulBy O (G.A (k + m)) (p ^ m) a) ∧ ∀ q, fibreRank (μ : G.A k →ₐ[O] G.A (k + m)).toLinearMap q = fibreDim (G.A k) q := by sorry
