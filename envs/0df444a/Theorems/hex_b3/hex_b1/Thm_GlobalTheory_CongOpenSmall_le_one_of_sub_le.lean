-- Prove2me | Theorems.hex_b3.hex_b1.Thm_GlobalTheory_CongOpenSmall_le_one_of_sub_le
-- name    : GlobalTheory.CongOpenSmall.le_one_of_sub_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:10:04.66446+00:00
-- url     : https://prove2.me/theorems/b3b198e3-5cdf-58a5-b0ff-dec439827851
-- title:
--   Cong Open Small: le one of sub le
-- statement:
--   The Cong Open Small construction uses the le one of sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdicCompletionCongruenceSubgroupsOpenCompactSmal.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdicCompletionCongruenceSubgroupsOpenCompactSmal.lean#L24-L27

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
import Definitions.hex_45.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdicCompletionCongruenceSubgroupsOpenCompactSmal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CongOpenSmall
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (a : ℕ)
variable {w a}

theorem GlobalTheory.CongOpenSmall.le_one_of_sub_le {x y : w.adicCompletion E} {c : WithZero (Multiplicative ℤ)} (hc : c ≤ 1)
    (hy : Valued.v y ≤ 1) (h : Valued.v (x - y) ≤ c) : Valued.v x ≤ 1 := by sorry
