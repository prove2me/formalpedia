-- Prove2me | Theorems.hex_bd.hex_54.Thm_GlobalTheory_CompanionTheory_LatPolyB_padic_poly_graded_smul_pow
-- name    : GlobalTheory.CompanionTheory.LatPolyB.padic_poly_graded_smul_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:28:51.306147+00:00
-- url     : https://prove2.me/theorems/bd54dc58-da2f-55b0-8b43-51854d67fa9c
-- title:
--   Lat Poly B: padic poly graded smul pow
-- statement:
--   The Lat Poly B construction uses the padic poly graded smul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TruncatedPolyLatticeHyp.lean#L41-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TruncatedPolyLatticeHyp.lean#L41-L59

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

theorem GlobalTheory.CompanionTheory.LatPolyB.padic_poly_graded_smul_pow (m i : ℕ) (hi : i < m) (a : ℤ_[l][X])
    (b : ℚ_[l][X] ⧸ Ideal.span {(X : ℚ_[l][X]) ^ m})
    (h : ((Ideal.Quotient.mk (Ideal.span {(X : ℚ_[l][X]) ^ m})).comp (Polynomial.mapRingHom (PadicInt.Coe.ringHom (p := l)))) a *
      ((Ideal.Quotient.mk (Ideal.span {(X : ℚ_[l][X]) ^ m})).comp (Polynomial.mapRingHom (PadicInt.Coe.ringHom (p := l)))) X ^ i =
      ((Ideal.Quotient.mk (Ideal.span {(X : ℚ_[l][X]) ^ m})).comp (Polynomial.mapRingHom (PadicInt.Coe.ringHom (p := l)))) X ^ (i + 1) * b) :
    X ∣ a := by sorry
