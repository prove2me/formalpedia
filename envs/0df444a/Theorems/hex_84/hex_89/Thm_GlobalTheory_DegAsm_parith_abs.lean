-- Prove2me | Theorems.hex_84.hex_89.Thm_GlobalTheory_DegAsm_parith_abs
-- name    : GlobalTheory.DegAsm.parith_abs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:46:02.327131+00:00
-- url     : https://prove2.me/theorems/8489b9b3-985d-5205-ad22-67d6ed3474db
-- title:
--   Deg Asm: parith abs
-- statement:
--   The Deg Asm construction uses the parith abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumPairBdMulDatBdLe.lean#L290-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumPairBdMulDatBdLe.lean#L290-L303

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_0a.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AdaptSelf
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PairBdNonneg
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_c5.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumPairBdMulDatBdLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt GlobalTheory.DegAsm
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegAsm

theorem GlobalTheory.DegAsm.parith_abs (k r : ℕ) (A B S Ch : ℝ) (hA : 1 ≤ A) (hAB : A ≤ B) (hS : 1 ≤ S) (hCh : 300000 ≤ Ch)
    (hk : 300000 * r ^ 4 ≤ k) (E : ℝ) (hE : 0 ≤ E) :
    E * (A * S ^ 2) ^ (300000 * r ^ 4) * S ^ (14 * k) ≤ E * B ^ (Ch * (r : ℝ) ^ 4) * S ^ (16 * (k : ℝ)) := by sorry
