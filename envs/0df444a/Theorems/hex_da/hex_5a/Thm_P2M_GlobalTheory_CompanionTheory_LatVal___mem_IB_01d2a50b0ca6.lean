-- Prove2me | Theorems.hex_da.hex_5a.Thm_P2M_GlobalTheory_CompanionTheory_LatVal___mem_IB_01d2a50b0ca6
-- name    : P2M_GlobalTheory_CompanionTheory_LatVal___mem_IB_01d2a50b0ca6
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:30:37.601145+00:00
-- url     : https://prove2.me/theorems/da5a1863-80b9-51ac-9718-4a2a6a5c2b92
-- title:
--   P2 M Global Theory Companion Theory Lat Val   mem IB 01d2a50b0ca6: P2 M Global Theory Companion Theory Lat Val   mem IB 01d2a50b0ca6
-- statement:
--   The P2 M Global Theory Companion Theory Lat Val   mem IB 01d2a50b0ca6 construction uses the P2 M Global Theory Companion Theory Lat Val   mem IB 01d2a50b0ca6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeIdealQuotientChain.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeIdealQuotientChain.lean#L13-L16

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_31.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIdealQuotientChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatVal
variable {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ)

theorem P2M_GlobalTheory_CompanionTheory_LatVal___mem_IB_01d2a50b0ca6 : Lat.η f ξ l M ∈ Lat.IB f ξ := by sorry

alias «GlobalTheory».«CompanionTheory».«LatVal».«η_mem_IB» := P2M_GlobalTheory_CompanionTheory_LatVal___mem_IB_01d2a50b0ca6
