-- Prove2me | Theorems.hex_d6.hex_62.Thm_GlobalTheory_ScalInt_exists_normalise
-- name    : GlobalTheory.ScalInt.exists_normalise
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:45:10.4925+00:00
-- url     : https://prove2.me/theorems/d6628011-45c4-5dc9-b699-4b4c746d57f5
-- title:
--   Scal Int: exists normalise
-- statement:
--   The Scal Int construction uses the exists normalise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsScalarMulIntegralOfNormalizesSymmetricLevel.lean#L9-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsScalarMulIntegralOfNormalizesSymmetricLevel.lean#L9-L25

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymEdgeStableSubmoduleEqTopStatement
import Definitions.hex_b6.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KerReductionLeRangeReductionOfMulEqSmulStatement
import Definitions.hex_ca.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsScalarMulIntegralOfNormalizesSymmetricLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
open GlobalTheory GlobalTheory.ScalInt

theorem GlobalTheory.ScalInt.exists_normalise {K : Type} [Field K] (O : ValuationSubring K) {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (hM : M ≠ 0) : ∃ c : Kˣ, (∀ i j, (c : K)⁻¹ * M i j ∈ O) ∧ ∃ i j, (c : K)⁻¹ * M i j = 1 := by sorry
