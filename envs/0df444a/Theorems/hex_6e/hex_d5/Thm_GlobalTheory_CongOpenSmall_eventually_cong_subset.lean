-- Prove2me | Theorems.hex_6e.hex_d5.Thm_GlobalTheory_CongOpenSmall_eventually_cong_subset
-- name    : GlobalTheory.CongOpenSmall.eventually_cong_subset
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:12:47.421037+00:00
-- url     : https://prove2.me/theorems/6ed5bc03-a8ab-5dd4-b589-2f5d9db32e78
-- title:
--   Cong Open Small: eventually cong subset
-- statement:
--   The Cong Open Small construction uses the eventually cong subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdicCompletionCongruenceSubgroupsOpenCompactSmal.lean#L188-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdicCompletionCongruenceSubgroupsOpenCompactSmal.lean#L188-L236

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

theorem GlobalTheory.CongOpenSmall.eventually_cong_subset (l : w.adicCompletionIntegers E) (hl : Valued.v (l : w.adicCompletion E) < 1)
    (N : Set (GL (Fin a) (w.adicCompletion E))) (hN : N ∈ 𝓝 (1 : GL (Fin a) (w.adicCompletion E))) :
    ∀ᶠ m : ℕ in atTop, (cong w a (l ^ m) : Set (GL (Fin a) (w.adicCompletion E))) ⊆ N := by sorry
