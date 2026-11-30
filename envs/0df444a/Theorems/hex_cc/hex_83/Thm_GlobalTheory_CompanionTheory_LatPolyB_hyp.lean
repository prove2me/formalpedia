-- Prove2me | Theorems.hex_cc.hex_83.Thm_GlobalTheory_CompanionTheory_LatPolyB_hyp
-- name    : GlobalTheory.CompanionTheory.LatPolyB.hyp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:31:04.975403+00:00
-- url     : https://prove2.me/theorems/cc83946a-960c-5926-bcbe-24fec580b26f
-- title:
--   Lat Poly B: hyp
-- statement:
--   The Lat Poly B construction uses the hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TruncatedPolyLatticeHyp.lean#L61-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TruncatedPolyLatticeHyp.lean#L61-L91

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_e1.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedPolyLatticeHyp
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
open DividedPowers CrystallineSemistableComparison.Pb Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatPolyB
variable (l : ℕ) [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.LatPolyB.hyp : ∀ (l : ℕ) [Fact l.Prime] (m : ℕ), 1 ≤ m → Lat.Hyp ((Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℚ_[l]) ^ m})).comp (Polynomial.mapRingHom (PadicInt.Coe.ringHom (p := l)))) Polynomial.X l m := by sorry
