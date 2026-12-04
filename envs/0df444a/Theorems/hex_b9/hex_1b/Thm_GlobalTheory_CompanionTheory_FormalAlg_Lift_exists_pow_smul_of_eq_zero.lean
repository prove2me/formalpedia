-- Prove2me | Theorems.hex_b9.hex_1b.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_exists_pow_smul_of_eq_zero
-- name    : GlobalTheory.CompanionTheory.FormalAlg.Lift.exists_pow_smul_of_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:50:27.097715+00:00
-- url     : https://prove2.me/theorems/b91b3501-7e35-5b95-b1ad-2db8369db9b7
-- title:
--   Lift: exists pow smul of eq zero
-- statement:
--   The Lift construction uses the exists pow smul of eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalLiftClosedEmbedding.lean#L53-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalLiftClosedEmbedding.lean#L53-L63

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_9f.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningAffinePreimageStatement
import Definitions.hex_58.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningCechCoverCompatible
import Definitions.hex_a6.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningCechRestrictionCommutesStatement
import Definitions.hex_0f.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningTwistedSectionTransition
import Definitions.hex_41.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftClosedEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
variable {ι R : Type} [CommRing R] {A : ℤ → Type} [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
  {x : ι → ∀ n, A n →ₗ[R] A (n + 1)} (hx : OperatorsCommute x)

theorem GlobalTheory.CompanionTheory.FormalAlg.Lift.exists_pow_smul_of_eq_zero (i : ι) (k : ℕ) : ∀ (t : ℤ) (a : A t), t + k = 0 →
    ∃ b : A 0, (MvPolynomial.X i : MvPolynomial ι R) ^ k • GrSum.of hx t a = GrSum.of hx 0 b := by sorry
