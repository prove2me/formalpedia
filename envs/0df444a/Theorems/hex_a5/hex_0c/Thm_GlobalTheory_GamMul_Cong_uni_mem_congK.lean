-- Prove2me | Theorems.hex_a5.hex_0c.Thm_GlobalTheory_GamMul_Cong_uni_mem_congK
-- name    : GlobalTheory.GamMul.Cong.uni_mem_congK
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:00:20.983453+00:00
-- url     : https://prove2.me/theorems/a50c77d2-0505-5f59-9c22-cf0c582cae8d
-- title:
--   Cong: uni mem cong K
-- statement:
--   The Cong construction uses the uni mem cong K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmallOpenCompactNormal.lean#L121-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmallOpenCompactNormal.lean#L121-L135

import Mathlib
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_dd.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixIntegralIntegrableLinear
import Definitions.hex_62.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmallOpenCompactNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
noncomputable section
open GlobalTheory GlobalTheory.GamMul GlobalTheory.GamMul.Cong
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.GamMul.Cong.uni_mem_congK {m m₁ m₂ : ℕ} {c : kˣ} (hc : valuation k (c : k) ≤ 1) {y : Matrix (Fin m₁) (Fin m₂) k}
    (hy : y ∈ box m₁ m₂ c) : uni m 0 m₁ y ∈ congK m c := by sorry
