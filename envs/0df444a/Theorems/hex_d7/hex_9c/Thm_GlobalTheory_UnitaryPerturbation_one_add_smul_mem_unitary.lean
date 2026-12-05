-- Prove2me | Theorems.hex_d7.hex_9c.Thm_GlobalTheory_UnitaryPerturbation_one_add_smul_mem_unitary
-- name    : GlobalTheory.UnitaryPerturbation.one_add_smul_mem_unitary
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:48:00.204938+00:00
-- url     : https://prove2.me/theorems/d79ce0c0-cb8e-527b-9e23-71e894beeaeb
-- title:
--   Unitary Perturbation: one add smul mem unitary
-- statement:
--   The Unitary Perturbation construction uses the one add smul mem unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneAddSmulMemUnitary.lean#L7-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneAddSmulMemUnitary.lean#L7-L35

import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_53.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneAddSmulMemUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.UnitaryPerturbation

theorem GlobalTheory.UnitaryPerturbation.one_add_smul_mem_unitary {n : ℕ} {Hm : GlobalTheory.HolDict.Mt n} (hH : Matrix.IsHermitian Hm) (v : Fin n → ℂ) (z : ℂ)
    (hz : star z + z + star z * z * star v ⬝ᵥ Matrix.mulVec Hm v = (0 : ℂ)) :
    (1 : Matrix (Fin n) (Fin n) ℂ) + z • (Matrix.vecMulVec v (star v) * Hm) ∈ Formalism.QuantumDeterminants.UH Hm := by sorry
