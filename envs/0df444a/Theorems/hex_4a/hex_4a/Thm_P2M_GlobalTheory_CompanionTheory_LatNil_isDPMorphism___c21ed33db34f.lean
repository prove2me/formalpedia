-- Prove2me | Theorems.hex_4a.hex_4a.Thm_P2M_GlobalTheory_CompanionTheory_LatNil_isDPMorphism___c21ed33db34f
-- name    : P2M_GlobalTheory_CompanionTheory_LatNil_isDPMorphism___c21ed33db34f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:55:16.290052+00:00
-- url     : https://prove2.me/theorems/4a4ab6d6-328e-5ea3-a8db-3cc2725f95bc
-- title:
--   P2 M Global Theory Companion Theory Lat Nil is DPMorphism   c21ed33db34f: P2 M Global Theory Companion Theory Lat Nil is DPMorphism   c21ed33db34f
-- statement:
--   The P2 M Global Theory Companion Theory Lat Nil is DPMorphism   c21ed33db34f construction uses the P2 M Global Theory Companion Theory Lat Nil is DPMorphism   c21ed33db34f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeFiltrationTopEqBot.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeFiltrationTopEqBot.lean#L10-L15

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_54.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerFiltrationSpanPowStatement
import Definitions.hex_da.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFiltrationTopEqBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatNil

theorem P2M_GlobalTheory_CompanionTheory_LatNil_isDPMorphism___c21ed33db34f {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ)
    (hc : Lat.DPClosed (Lat.ι f ξ l M) (Lat.γB f ξ)) :
    IsDPMorphism (Lat.γ f ξ l M hc) (Lat.γB f ξ) (Lat.ι f ξ l M) := by sorry

alias «GlobalTheory».«CompanionTheory».«LatNil».«isDPMorphism_ι» := P2M_GlobalTheory_CompanionTheory_LatNil_isDPMorphism___c21ed33db34f
