-- Prove2me | Theorems.hex_93.hex_71.Thm_GlobalTheory_SimilLocal_exists_coords_pow
-- name    : GlobalTheory.SimilLocal.exists_coords_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:58:52.580687+00:00
-- url     : https://prove2.me/theorems/93717cc9-0908-5fd9-bea7-fd42e95957b2
-- title:
--   Simil Local: exists coords pow
-- statement:
--   The Simil Local construction uses the exists coords pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsL2ValFieldOrDvrSplitKernel.lean#L117-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsL2ValFieldOrDvrSplitKernel.lean#L117-L136

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IndepOnEmpty
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChange
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_15.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsGenSimilitudePull
import Definitions.hex_c1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNormalisedIsoPullbackMulByM
import Definitions.hex_4a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNormalisingUnitSimilitudeOrigin
import Definitions.hex_1d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSectionBoxProductDivGenerator
import Definitions.hex_33.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSquareDeterminantComparisonIsAlgClosed
import Definitions.hex_18.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsPointThetaPullbacksIsUnit
import Definitions.hex_fc.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_EqOfSimilitudeIsoQuotientKernelInvariantStatement
import Definitions.hex_8e.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisBaseChangeRelativeBasisPulledBackSectionsStatement
import Definitions.hex_7e.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PullbackSectionsBasisAffineBaseChangeOfAffineStatement
import Definitions.hex_c3.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PullbackSectionsBasisOfAffineOpensStatement
import Definitions.hex_9d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PullbackSectionsSpanTwistedOfIndepSpanStatement
import Definitions.hex_d6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BoxProductsSpanExternalPowersOfBoxSpanStatement
import Definitions.hex_0b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SimilitudeIsoThetaProductBaseChangeStatement
import Definitions.hex_77.hex_04.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsL2ValFieldOrDvrSplitKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.SimilLocal
open GlobalTheory.RelBasis GlobalTheory.SimilDet

theorem GlobalTheory.SimilLocal.exists_coords_pow (laws : Out.Laws) (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (x : KeyIn R)
    (m : ℕ) (hm : 1 ≤ m) (b : Fin (m ^ x.P.g) → RR x m) (hb : IsBasis x b) (n : ℕ)
    (s : LB.Sec (LB.LinComb x.P.L (K := Fin n) (fun c => (Out.powPr x.P.A c).left) (fun _ => (m : ℤ)))) :
    ∃ q : (Fin n → Fin (m ^ x.P.g)) → R, ∀ (Z : Scheme.{0}) (r : Z ⟶ (Out.powObj x.P.A n).left) (z : Z) J,
      Good x.P.L z J → sval s r z J = ∑ I, gs r z ⊤ (cst (Out.powObj x.P.A n).hom ⊤ (q I)) *
        ∏ c, gs (r ≫ (Out.powPr x.P.A c).left) z (x.P.L.U (J (r ≫ (Out.powPr x.P.A c).left)))
          ((b (I c)).f (J (r ≫ (Out.powPr x.P.A c).left))) := by sorry
