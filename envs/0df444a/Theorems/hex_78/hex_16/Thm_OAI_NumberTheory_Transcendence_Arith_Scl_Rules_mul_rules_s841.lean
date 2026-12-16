-- Prove2me | Theorems.hex_78.hex_16.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_s841
-- name    : OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T11:15:22.155489+00:00
-- url     : https://prove2.me/theorems/781651ed-b849-5f8d-85f6-6b9360583568
-- title:
--   OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841: intermediate lemma from OpenAI, Algebraic independence of odd zeta values
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_rat`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_alg` and `OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV.zagier_conjecture`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Algebraic independence of odd zeta values*, OpenAI Math Release, December 9, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules` of [lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.Transcendence.Arith.Scl.Rules`):
--
--   ```lean
--   theorem mul_rules_s841 (b : Bool) (x y : ℝ) :
--       (0 < x → 0 < y → 0 < x * y) ∧
--       (0 < x → y < 0 → x * y < 0) ∧
--       (x < 0 → 0 < y → x * y < 0) ∧
--       (x < 0 → y < 0 → 0 < x * y) ∧
--       (0 ≤ x → 0 ≤ y → 0 ≤ x * y) ∧
--       (0 ≤ x → y ≤ 0 → x * y ≤ 0) ∧
--       (x ≤ 0 → 0 ≤ y → x * y ≤ 0) ∧
--       (x ≤ 0 → y ≤ 0 → 0 ≤ x * y) ∧
--       (0 ≤ x → x ≤ 0 → x * y = 0) ∧
--       (0 ≤ y → y ≤ 0 → x * y = 0) ∧
--       (0 < x * y → L b (x * y) = L b x +ₗ L b y) ∧
--       (x * y < 0 → L b (x * y) = L b x +ₗ L b y)
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add` (definitions bundle `OAIQ841OZ000` of this split); `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L` (definitions bundle `OAIQ841OZ001` of this split).
--
--   **Used by.** The proofs of `OAI.NumberTheory.Transcendence.LoopD.Engine.EngineScales.assembled_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_17739_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_17750_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_17832_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_17892_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_18233_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_18250_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_18347_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_18435_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_18464_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_18481_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_18552_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_18576_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_18607_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_18608_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_18666_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_18689_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_18712_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_18713_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_18715_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_18718_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_18721_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_18753_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_18754_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_18782_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_18783_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_18785_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19022_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19025_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19100_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19109_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19124_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19145_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19148_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19152_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19156_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19157_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19166_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19176_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19177_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19180_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19181_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19184_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19190_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19195_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19196_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19198_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19267_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19303_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19305_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19354_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19416_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19506_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19507_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19592_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19594_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19595_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19598_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19667_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19668_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19669_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19670_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19672_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19674_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19675_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19680_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_20098_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_20120_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_20664_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_21358_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_22049_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_22211_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_22218_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_22222_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_22229_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_22261_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_22459_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_22538_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_22716_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_22840_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_22914_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23001_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23017_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23028_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23084_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23115_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23142_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23152_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23157_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23216_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23251_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23335_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23344_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23374_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23380_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23400_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23402_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23416_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23417_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23442_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23449_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23451_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23478_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23482_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23492_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23494_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23496_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23499_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23502_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23508_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23509_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23516_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23521_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23527_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23531_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23535_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23536_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23540_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23567_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23598_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23602_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23627_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23629_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23637_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23718_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23862_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23903_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_24097_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_24113_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_24117_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_24118_s841`, `OAI.NumberTheory.Transcendence.LoopD.WorldScales.assembled_s841`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_10895_s841`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_10941_s841`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11018_s841`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11114_s841`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11266_s841`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11295_s841`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11318_s841`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11322_s841`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11394_s841`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11396_s841`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11415_s841`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11418_s841`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11419_s841`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11423_s841`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11424_s841`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_9798_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.M_quota_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Y_quota_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.alphabet_cost_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.bit_size_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.bridge_step_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.cap_pos_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.charge_floor_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.chips_fit_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.close_family_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.demo_obstruction_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.dye_le_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_1936_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_1937_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2713_1_1003_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_5955_1_194_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_6659_1_545_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_8471_1_741_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_2176_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_2214_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_2221_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_2041_1_1778_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_2041_1_1809_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_8828_1_2064_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_8828_1_2065_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1282_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1342_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_200_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_28_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.family_height_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.format_aux_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.format_sector_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.gas_le_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ideal_bound_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ideal_obstruction_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.idle_size_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.lost_on_collapse_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.nudge_bound_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.obstruction_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.one_le_quota_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.prec_nonneg_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.precision_room_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.sectors_quota_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.shift_le_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.terminal_step_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.toll_to_quota_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.via_local_s841` and `OAI.NumberTheory.Transcendence.Mobile.MobilePrinciple.assemblyStep_s841` of this split import it.
-- source:
--   OpenAI, Algebraic independence of odd zeta values, OpenAI Math Release, December 9, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean (declaration OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules)

import Lean
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_9f.hex_c1.Def_OAIQ841OZ000
import Definitions.hex_b1.hex_db.Def_OAIQ841OZ001

section

attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

variable {b : Bool} {x y : ℝ}

local infixl:65 " +ₗ " => RealTerm.add

section

theorem mul_rules_s841 (b : Bool) (x y : ℝ) :
    (0 < x → 0 < y → 0 < x * y) ∧
    (0 < x → y < 0 → x * y < 0) ∧
    (x < 0 → 0 < y → x * y < 0) ∧
    (x < 0 → y < 0 → 0 < x * y) ∧
    (0 ≤ x → 0 ≤ y → 0 ≤ x * y) ∧
    (0 ≤ x → y ≤ 0 → x * y ≤ 0) ∧
    (x ≤ 0 → 0 ≤ y → x * y ≤ 0) ∧
    (x ≤ 0 → y ≤ 0 → 0 ≤ x * y) ∧
    (0 ≤ x → x ≤ 0 → x * y = 0) ∧
    (0 ≤ y → y ≤ 0 → x * y = 0) ∧
    (0 < x * y → L b (x * y) = L b x +ₗ L b y) ∧
    (x * y < 0 → L b (x * y) = L b x +ₗ L b y) := by
  sorry

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

end
