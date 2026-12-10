-- Prove2me | Theorems.hex_9f.hex_df.Thm_GlobalTheory_CompanionTheory_GroupLaw_bi_of_pull
-- name    : GlobalTheory.CompanionTheory.GroupLaw.bi_of_pull
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T05:16:47.104053+00:00
-- url     : https://prove2.me/theorems/9fdf4fe6-4541-502a-85b8-658ab716d3a6
-- title:
--   Group Law: bi of pull
-- statement:
--   The Group Law construction uses the bi of pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BilinearStatementWithDescentHypotheses.lean#L577-L582
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BilinearStatementWithDescentHypotheses.lean#L577-L582

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_1f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechTripleRestrictCompositeInjectiveSecond
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
import Definitions.hex_79.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BilinearStatementWithDescentHypotheses
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF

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
variable {R : Type} [CommRing R]
variable (A : Over (Sp R)) [GrpObj A]
variable {A}

theorem GlobalTheory.CompanionTheory.GroupLaw.bi_of_pull {Y : Over (Sp R)} (m p q : Y ⟶ A) (sY : Stein (OAff Y.hom)) (pY : Par (OAff Y.hom))
    (hO : Function.Bijective fun x : HO1 A.hom × HO1 A.hom ↦ PO p x.1 + PO q x.2)
    (hF : Function.Bijective fun x : GlobForm A.hom × GlobForm A.hom ↦ PF p x.1 + PF q x.2)
    (mO : ∀ c, PO m c = PO p c + PO q c) (mF : ∀ c, PF m c = PF p c + PF q c)
    (mH : ∀ c, PH m c = PH p c + PH q c) : Bi (OAff A.hom) := by sorry
