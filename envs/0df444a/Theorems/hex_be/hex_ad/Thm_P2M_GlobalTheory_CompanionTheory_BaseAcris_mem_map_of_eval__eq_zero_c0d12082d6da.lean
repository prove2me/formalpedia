-- Prove2me | Theorems.hex_be.hex_ad.Thm_P2M_GlobalTheory_CompanionTheory_BaseAcris_mem_map_of_eval__eq_zero_c0d12082d6da
-- name    : P2M_GlobalTheory_CompanionTheory_BaseAcris_mem_map_of_eval__eq_zero_c0d12082d6da
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:50:46.351679+00:00
-- url     : https://prove2.me/theorems/bead48cf-ec4a-5ed2-9ff4-bfb6061416ed
-- title:
--   P2 M Global Theory Companion Theory Base Acris mem map of eval  eq zero c0d12082d6da: P2 M Global Theory Companion Theory Base Acris mem map of eval  eq zero c0d12082d6da
-- statement:
--   The P2 M Global Theory Companion Theory Base Acris mem map of eval  eq zero c0d12082d6da construction uses the P2 M Global Theory Companion Theory Base Acris mem map of eval  eq zero c0d12082d6da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PeriodRingComparisonOfBase.lean#L81-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PeriodRingComparisonOfBase.lean#L81-L86

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_75.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingComparisonOfBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BaseAcris
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)

theorem P2M_GlobalTheory_CompanionTheory_BaseAcris_mem_map_of_eval__eq_zero_c0d12082d6da (B : Type) [CommRing B] (π : B) (n : ℕ)
    (a : AdicCompletion (Ideal.span {π}) B) (h : AdicCompletion.evalₐ (Ideal.span {π}) n a = 0) :
    a ∈ (Ideal.span {π} ^ n).map (algebraMap B (AdicCompletion (Ideal.span {π}) B)) := by sorry

alias «GlobalTheory».«CompanionTheory».«BaseAcris».«mem_map_of_evalₐ_eq_zero» := P2M_GlobalTheory_CompanionTheory_BaseAcris_mem_map_of_eval__eq_zero_c0d12082d6da
