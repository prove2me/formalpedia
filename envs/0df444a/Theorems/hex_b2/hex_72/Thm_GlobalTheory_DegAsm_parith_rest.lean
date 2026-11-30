-- Prove2me | Theorems.hex_b2.hex_72.Thm_GlobalTheory_DegAsm_parith_rest
-- name    : GlobalTheory.DegAsm.parith_rest
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:46:00.247125+00:00
-- url     : https://prove2.me/theorems/b272e87e-b193-509f-b05a-36e98f3d12b2
-- title:
--   Deg Asm: parith rest
-- statement:
--   The Deg Asm construction uses the parith rest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumPairBdMulDatBdLe.lean#L85-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumPairBdMulDatBdLe.lean#L85-L103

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

theorem GlobalTheory.DegAsm.parith_rest (r : ℕ) (hr : 1 ≤ r) (c f Del Db NT U : ℝ) (hc : c ≤ 4 * r) (hU : 1 ≤ U) (h8 : 8 ^ (r + 1) ≤ U)
    (hf : f ^ 2 ≤ U) (hD : 1 ≤ Del) (hDU : Del ≤ U) (hN : 0 ≤ NT) (hNU : NT ≤ U) (hDb : 0 ≤ Db) (hDbU : Db ≤ U ^ r) :
    8 ^ (r + 1) * f ^ 2 * Del ^ (3 * c + 6) * NT ^ 2 * (Db * Del * NT) ^ (10000 * (r + 1) ^ 3) ≤ U ^ (250000 * r ^ 4) := by sorry
