-- Prove2me | Theorems.hex_a5.hex_b2.Thm_P2M_GlobalTheory_CompanionTheory_LatPdpEq___mem_7e1f0342407e
-- name    : P2M_GlobalTheory_CompanionTheory_LatPdpEq___mem_7e1f0342407e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:49:14.170774+00:00
-- url     : https://prove2.me/theorems/a5b2111d-98b3-59ce-bbac-e7f16aca54aa
-- title:
--   P2 M Global Theory Companion Theory Lat Pdp Eq   mem 7e1f0342407e: P2 M Global Theory Companion Theory Lat Pdp Eq   mem 7e1f0342407e
-- statement:
--   The P2 M Global Theory Companion Theory Lat Pdp Eq   mem 7e1f0342407e construction uses the P2 M Global Theory Companion Theory Lat Pdp Eq   mem 7e1f0342407e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeFiltrationComapSpanPow.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeFiltrationComapSpanPow.lean#L34-L35

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_4b.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSum
import Definitions.hex_5c.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerFiltrationSpanPow
import Definitions.hex_06.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeXiMulDpowSucc
import Definitions.hex_b1.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFiltrationComapSpanPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatPdpEq
variable {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ)

theorem P2M_GlobalTheory_CompanionTheory_LatPdpEq___mem_7e1f0342407e (x : Lat.A f ξ l M) : Lat.ι f ξ l M x ∈ Lat.sub f ξ l M := by sorry

alias «GlobalTheory».«CompanionTheory».«LatPdpEq».«ι_mem» := P2M_GlobalTheory_CompanionTheory_LatPdpEq___mem_7e1f0342407e
