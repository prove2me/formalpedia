-- Prove2me | Theorems.hex_c7.hex_bd.Thm_P2M_GlobalTheory_CompanionTheory_LatAdicClosedB___mem_d0f9742cfe17
-- name    : P2M_GlobalTheory_CompanionTheory_LatAdicClosedB___mem_d0f9742cfe17
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:02:41.764669+00:00
-- url     : https://prove2.me/theorems/c7bd7222-fa72-5f3e-87cf-5e111b6ecb5e
-- title:
--   P2 M Global Theory Companion Theory Lat Adic Closed B   mem d0f9742cfe17: P2 M Global Theory Companion Theory Lat Adic Closed B   mem d0f9742cfe17
-- statement:
--   The P2 M Global Theory Companion Theory Lat Adic Closed B   mem d0f9742cfe17 construction uses the P2 M Global Theory Companion Theory Lat Adic Closed B   mem d0f9742cfe17 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeFiltrationAdicClosed.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeFiltrationAdicClosed.lean#L22-L23

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_7b.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFiltrationLTorsionFreeStatement
import Definitions.hex_01.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSumStatement
import Definitions.hex_56.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFiltrationComapSpanPowStatement
import Definitions.hex_64.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFiltrationAdicClosed
import Theorems.hex_a5.hex_b2.Thm_P2M_GlobalTheory_CompanionTheory_LatPdpEq___mem_7e1f0342407e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatAdicClosedB
variable {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ)

theorem P2M_GlobalTheory_CompanionTheory_LatAdicClosedB___mem_d0f9742cfe17 (x : Lat.A f ξ l M) : Lat.ι f ξ l M x ∈ Lat.sub f ξ l M := by sorry

alias «GlobalTheory».«CompanionTheory».«LatAdicClosedB».«ι_mem» := P2M_GlobalTheory_CompanionTheory_LatAdicClosedB___mem_d0f9742cfe17
