-- Prove2me | Theorems.hex_86.hex_32.Thm_GlobalTheory_LatIndex_cast_quad
-- name    : GlobalTheory.LatIndex.cast_quad
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T16:42:48.681709+00:00
-- url     : https://prove2.me/theorems/86327912-947c-5bc4-b5ca-85add1e076dc
-- title:
--   Lat Index: cast quad
-- statement:
--   The Lat Index construction uses the cast quad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetSqMulPowLeProdBilinFormLatticeBasis.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetSqMulPowLeProdBilinFormLatticeBasis.lean#L11-L14

import Mathlib
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_1d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosSemidefRealDetLeProdDiagStatement
import Definitions.hex_31.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MinkowskiDetBoundGramOfDetNeZero
import Definitions.hex_c5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSqMulPowLeProdBilinFormLatticeBasis
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
open GlobalTheory GlobalTheory.LatIndex
open Matrix

theorem GlobalTheory.LatIndex.cast_quad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (z : Fin n → ℤ) :
    (((z ⬝ᵥ M *ᵥ z : ℤ)) : ℝ) =
      (fun i => (z i : ℝ)) ⬝ᵥ M.map (Int.cast : ℤ → ℝ) *ᵥ (fun i => (z i : ℝ)) := by sorry
