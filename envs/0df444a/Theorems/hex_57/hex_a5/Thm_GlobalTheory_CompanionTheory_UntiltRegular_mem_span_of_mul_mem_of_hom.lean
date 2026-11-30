-- Prove2me | Theorems.hex_57.hex_a5.Thm_GlobalTheory_CompanionTheory_UntiltRegular_mem_span_of_mul_mem_of_hom
-- name    : GlobalTheory.CompanionTheory.UntiltRegular.mem_span_of_mul_mem_of_hom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:51:26.903814+00:00
-- url     : https://prove2.me/theorems/57a5039e-144f-520b-bcbd-cb8f3830c3c6
-- title:
--   Untilt Regular: mem span of mul mem of hom
-- statement:
--   The Untilt Regular construction uses the mem span of mul mem of hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PerfectoidXiNonZeroDivisor.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PerfectoidXiNonZeroDivisor.lean#L11-L16

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_ac.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectoidXiNonZeroDivisor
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UntiltRegular
variable {W R : Type*} [CommRing W] [CommRing R]

theorem GlobalTheory.CompanionTheory.UntiltRegular.mem_span_of_mul_mem_of_hom {l xi : W} (φ : W →+* R)
    (hmem : ∀ y, y ∈ Ideal.span {l} ↔ φ y = 0) (hxi : φ xi ∈ nonZeroDivisors R) (y : W)
    (h : xi * y ∈ Ideal.span {l}) : y ∈ Ideal.span {l} := by sorry
