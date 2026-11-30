-- Prove2me | Theorems.hex_b3.hex_fc.Thm_GlobalTheory_TorsDim_fibreDim_quot_torsionIdeal
-- name    : GlobalTheory.TorsDim.fibreDim_quot_torsionIdeal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:09:25.905272+00:00
-- url     : https://prove2.me/theorems/b3fc4316-ba7c-56fc-99ce-d1f8e7896723
-- title:
--   Tors Dim: fibre Dim quot torsion Ideal
-- statement:
--   The Tors Dim construction uses the fibre Dim quot torsion Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionFibreDimQuotientPDivGroupLevel.lean#L11-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionFibreDimQuotientPDivGroupLevel.lean#L11-L53

import Mathlib
import Definitions.hex_64.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRetractionMulP
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_b5.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearMapFibreRankSplitCompSurjectiveStatement
import Definitions.hex_f6.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulPowFibreRankEqPDivGroupStatement
import Definitions.hex_9d.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFibreDimQuotientPDivGroupLevel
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
open GlobalTheory GlobalTheory.TorsDim

theorem GlobalTheory.TorsDim.fibreDim_quot_torsionIdeal : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] (G : PDivGroup p O) (k m : ℕ), 1 ≤ k → ∀ (B : Type) [CommRing B] [HopfAlgebra O B] [IsCocomm O B] [Module.Finite O B] [Module.Projective O B] (j : B →ₐc[O] G.A (k + m)) (ρ : G.A (k + m) →ₗ[O] B), (∀ b, ρ (j b) = b) → torsionIdeal O (G.A (k + m)) p ≤ kerIdeal j → ∀ q : PrimeSpectrum O, fibreDim (B ⧸ torsionIdeal O B (p ^ m)) q = p ^ (m * G.height) := by sorry
