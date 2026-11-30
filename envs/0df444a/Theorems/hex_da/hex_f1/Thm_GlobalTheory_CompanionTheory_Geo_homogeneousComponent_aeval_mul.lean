-- Prove2me | Theorems.hex_da.hex_f1.Thm_GlobalTheory_CompanionTheory_Geo_homogeneousComponent_aeval_mul
-- name    : GlobalTheory.CompanionTheory.Geo.homogeneousComponent_aeval_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:55:47.928332+00:00
-- url     : https://prove2.me/theorems/daf16a77-7fc5-5e04-83fb-9362bfff18c6
-- title:
--   Geo: homogeneous Component aeval mul
-- statement:
--   The Geo construction uses the homogeneous Component aeval mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HomogeneousIntegralExpression.lean#L61-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HomogeneousIntegralExpression.lean#L61-L84

import Mathlib
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_35.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousIntegralExpression
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Geo
open MvPolynomial

theorem GlobalTheory.CompanionTheory.Geo.homogeneousComponent_aeval_mul {K σ : Type} [Field K] {m e : ℕ} (he : 0 < e)
    (y : Fin m → MvPolynomial σ K) (hy : ∀ k, (y k).IsHomogeneous e)
    (C : MvPolynomial (Fin m) K) (r t : ℕ) (b : MvPolynomial σ K) (hb : b.IsHomogeneous t) :
    homogeneousComponent (e * r + t) (aeval y C * b) = aeval y (homogeneousComponent r C) * b := by sorry
