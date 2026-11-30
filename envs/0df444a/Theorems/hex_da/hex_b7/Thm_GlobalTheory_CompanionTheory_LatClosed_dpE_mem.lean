-- Prove2me | Theorems.hex_da.hex_b7.Thm_GlobalTheory_CompanionTheory_LatClosed_dpE_mem
-- name    : GlobalTheory.CompanionTheory.LatClosed.dpE_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:02:45.83546+00:00
-- url     : https://prove2.me/theorems/dab7518b-afb8-5fd6-af83-71125aceebbb
-- title:
--   Lat Closed: dp E mem
-- statement:
--   The Lat Closed construction uses the dp E mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeFiltrationLAdicClosed.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeFiltrationLAdicClosed.lean#L25-L27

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

theorem GlobalTheory.CompanionTheory.LatClosed.dpE_mem {r i : ℕ} (h : r ≤ i) : Lat.dpE f ξ l M i ∈ Ideal.span {f ξ ^ r} := by sorry
