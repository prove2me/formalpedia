-- Prove2me | Theorems.hex_d4.hex_c0.Thm_GlobalTheory_DegAsm_parith_bracket
-- name    : GlobalTheory.DegAsm.parith_bracket
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:46:02.217277+00:00
-- url     : https://prove2.me/theorems/d4c0d6ae-3e9e-5452-aaa2-70ad8c0133c3
-- title:
--   Deg Asm: parith bracket
-- statement:
--   The Deg Asm construction uses the parith bracket property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumPairBdMulDatBdLe.lean#L61-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumPairBdMulDatBdLe.lean#L61-L83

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

theorem GlobalTheory.DegAsm.parith_bracket (k : ℕ) (M q q' Z : ℝ) (hM0 : 0 ≤ M) (hq : 0 ≤ q) (hq' : 0 ≤ q') (hqq : q' ≤ q) (hZ : 1 ≤ Z)
    (hqZ : q ≤ 1 / 2 * Z) :
    1 + M * (∑ s ∈ Finset.Ico 1 k, q ^ s) + q' ^ k ≤ (2 + 2 * M) * Z ^ k := by sorry
