-- Prove2me | Theorems.hex_85.hex_5c.Thm_GlobalTheory_CongOpenSmall_exists_small_ball
-- name    : GlobalTheory.CongOpenSmall.exists_small_ball
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:13:41.670409+00:00
-- url     : https://prove2.me/theorems/855c7c0a-f5b3-584b-baf7-a45d43f9422e
-- title:
--   Cong Open Small: exists small ball
-- statement:
--   The Cong Open Small construction uses the exists small ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdicCompletionCongruenceSubgroupsOpenCompactSmal.lean#L175-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdicCompletionCongruenceSubgroupsOpenCompactSmal.lean#L175-L186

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
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {a : ℕ}

theorem GlobalTheory.CongOpenSmall.exists_small_ball {x : w.adicCompletion E} {s : Set (w.adicCompletion E)} (hs : s ∈ 𝓝 x)
    {k : w.adicCompletion E} (hk : Valued.v k < 1) :
    ∃ m : ℕ, ∀ y, Valued.v (y - x) ≤ Valued.v k ^ m → y ∈ s := by sorry
