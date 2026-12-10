-- Prove2me | Theorems.hex_49.hex_6a.Thm_GlobalTheory_CompanionTheory_GroupLaw_sum_primitive
-- name    : GlobalTheory.CompanionTheory.GroupLaw.sum_primitive
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T05:14:43.203436+00:00
-- url     : https://prove2.me/theorems/496afca9-abb3-5e75-83d6-473fa6685a40
-- title:
--   Group Law: sum primitive
-- statement:
--   The Group Law construction uses the sum primitive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BilinearStatementWithDescentHypotheses.lean#L486-L489
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BilinearStatementWithDescentHypotheses.lean#L486-L489

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_1f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechTripleRestrictCompositeInjectiveSecond
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
import Definitions.hex_79.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BilinearStatementWithDescentHypotheses
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj KaehlerDifferential
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GroupLaw
variable {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  (a b : M →ₗ[R] N) (u v : N →ₗ[R] M)

theorem GlobalTheory.CompanionTheory.GroupLaw.sum_primitive (m : M →ₗ[R] N) (ua : ∀ x, u (a x) = x) (ub : ∀ x, u (b x) = 0)
    (va : ∀ x, v (a x) = 0) (vb : ∀ x, v (b x) = x) (um : ∀ x, u (m x) = x) (vm : ∀ x, v (m x) = x)
    (hz : ∀ c, u c = 0 → v c = 0 → c = 0) (x : M) : m x = a x + b x := by sorry
