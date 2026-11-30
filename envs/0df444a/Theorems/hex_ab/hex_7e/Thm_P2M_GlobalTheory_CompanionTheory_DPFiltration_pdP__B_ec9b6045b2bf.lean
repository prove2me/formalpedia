-- Prove2me | Theorems.hex_ab.hex_7e.Thm_P2M_GlobalTheory_CompanionTheory_DPFiltration_pdP__B_ec9b6045b2bf
-- name    : P2M_GlobalTheory_CompanionTheory_DPFiltration_pdP__B_ec9b6045b2bf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:31:30.124132+00:00
-- url     : https://prove2.me/theorems/ab7ef44e-088a-56ec-a0d1-bb087d63a2a9
-- title:
--   P2 M Global Theory Companion Theory DPFiltration pd P  B ec9b6045b2bf: P2 M Global Theory Companion Theory DPFiltration pd P  B ec9b6045b2bf
-- statement:
--   The P2 M Global Theory Companion Theory DPFiltration pd P  B ec9b6045b2bf construction uses the P2 M Global Theory Companion Theory DPFiltration pd P  B ec9b6045b2bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DividedPowerFiltrationSpanPow.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DividedPowerFiltrationSpanPow.lean#L50-L52

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_5c.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerFiltrationSpanPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DPFiltration

theorem P2M_GlobalTheory_CompanionTheory_DPFiltration_pdP__B_ec9b6045b2bf {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (r : ℕ) :
    pdP (Lat.γB f ξ) r = Ideal.span {f ξ ^ r} := by sorry

alias «GlobalTheory».«CompanionTheory».«DPFiltration».«pdP_γB» := P2M_GlobalTheory_CompanionTheory_DPFiltration_pdP__B_ec9b6045b2bf
