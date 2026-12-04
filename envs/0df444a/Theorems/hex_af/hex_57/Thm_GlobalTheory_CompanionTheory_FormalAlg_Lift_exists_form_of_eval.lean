-- Prove2me | Theorems.hex_af.hex_57.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_exists_form_of_eval
-- name    : GlobalTheory.CompanionTheory.FormalAlg.Lift.exists_form_of_eval
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:50:13.411544+00:00
-- url     : https://prove2.me/theorems/af57cfa8-0c38-56ff-a590-bed972cfab2e
-- title:
--   Lift: exists form of eval
-- statement:
--   The Lift construction uses the exists form of eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalLiftClosedEmbedding.lean#L15-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalLiftClosedEmbedding.lean#L15-L46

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

theorem GlobalTheory.CompanionTheory.FormalAlg.Lift.exists_form_of_eval {ι R B G : Type} [CommRing R] [CommRing B] [AddCommGroup G]
    [Module (MvPolynomial ι R) G] (φ : R →+* B) (r : ι → B) (μ : B →+ G) (i : ι)
    (hC : ∀ (a : R) (c : B), μ (φ a * c) = (MvPolynomial.C a : MvPolynomial ι R) • μ c)
    (hr : ∀ (j : ι) (c : B), (MvPolynomial.X i : MvPolynomial ι R) • μ (r j * c) =
      (MvPolynomial.X j : MvPolynomial ι R) • μ c) (P : MvPolynomial ι R) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∃ Q : MvPolynomial ι R, Q.IsHomogeneous n ∧
      (MvPolynomial.X i : MvPolynomial ι R) ^ n • μ (MvPolynomial.eval₂Hom φ r P) = Q • μ 1 := by sorry
