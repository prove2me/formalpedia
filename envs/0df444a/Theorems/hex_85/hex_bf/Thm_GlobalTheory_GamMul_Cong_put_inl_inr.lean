-- Prove2me | Theorems.hex_85.hex_bf.Thm_GlobalTheory_GamMul_Cong_put_inl_inr
-- name    : GlobalTheory.GamMul.Cong.put_inl_inr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:00:23.182755+00:00
-- url     : https://prove2.me/theorems/85bf1c1a-8512-505a-9d93-9b50e884ae0c
-- title:
--   Cong: put inl inr
-- statement:
--   The Cong construction uses the put inl inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmallOpenCompactNormal.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmallOpenCompactNormal.lean#L32-L36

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
variable {R : Type} [CommRing R] {m m₁ m₂ : ℕ}

theorem GlobalTheory.GamMul.Cong.put_inl_inr (h : m₁ + m₂ = m) (y : Matrix (Fin m₁) (Fin m₂) R) (i : Fin m₁) (j : Fin m₂) :
    put m 0 m₁ y (stdSum h (.inl i)) (stdSum h (.inr j)) = y i j := by sorry
