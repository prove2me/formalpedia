-- Prove2me | Theorems.hex_b8.hex_d7.Thm_GlobalTheory_GamMul_Cong_conj_mem_congK
-- name    : GlobalTheory.GamMul.Cong.conj_mem_congK
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:00:23.758377+00:00
-- url     : https://prove2.me/theorems/b8d73fb0-a034-5b4e-bdaf-0d522cc9606c
-- title:
--   Cong: conj mem cong K
-- statement:
--   The Cong construction uses the conj mem cong K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmallOpenCompactNormal.lean#L113-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmallOpenCompactNormal.lean#L113-L119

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

theorem GlobalTheory.GamMul.Cong.conj_mem_congK (m : ℕ) (c : kˣ) {x y : GL (Fin m) k} (hx : x ∈ KO k (Fin m)) (hy : y ∈ congK m c) :
    x * y * x⁻¹ ∈ congK m c := by sorry
