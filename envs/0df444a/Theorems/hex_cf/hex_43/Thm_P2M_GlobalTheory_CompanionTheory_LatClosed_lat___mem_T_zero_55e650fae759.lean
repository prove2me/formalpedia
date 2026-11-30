-- Prove2me | Theorems.hex_cf.hex_43.Thm_P2M_GlobalTheory_CompanionTheory_LatClosed_lat___mem_T_zero_55e650fae759
-- name    : P2M_GlobalTheory_CompanionTheory_LatClosed_lat___mem_T_zero_55e650fae759
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:02:40.866018+00:00
-- url     : https://prove2.me/theorems/cf43da94-a897-5735-bf0e-29145a8c1e52
-- title:
--   P2 M Global Theory Companion Theory Lat Closed lat   mem T zero 55e650fae759: P2 M Global Theory Companion Theory Lat Closed lat   mem T zero 55e650fae759
-- statement:
--   The P2 M Global Theory Companion Theory Lat Closed lat   mem T zero 55e650fae759 construction uses the P2 M Global Theory Companion Theory Lat Closed lat   mem T zero 55e650fae759 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeFiltrationLAdicClosed.lean#L128-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeFiltrationLAdicClosed.lean#L128-L129

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_7b.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFiltrationLTorsionFreeStatement
import Definitions.hex_01.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSumStatement
import Definitions.hex_56.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFiltrationComapSpanPowStatement
import Definitions.hex_dd.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFiltrationLAdicClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatClosed
variable {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ)
variable {f ξ l M}

theorem P2M_GlobalTheory_CompanionTheory_LatClosed_lat___mem_T_zero_55e650fae759 (x : Lat.A f ξ l M) : Lat.ι f ξ l M x ∈ T f ξ l M 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«LatClosed».«lat_ι_mem_T_zero» := P2M_GlobalTheory_CompanionTheory_LatClosed_lat___mem_T_zero_55e650fae759
