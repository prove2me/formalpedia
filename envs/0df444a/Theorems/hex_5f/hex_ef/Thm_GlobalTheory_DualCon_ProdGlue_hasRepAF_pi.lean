-- Prove2me | Theorems.hex_5f.hex_ef.Thm_GlobalTheory_DualCon_ProdGlue_hasRepAF_pi
-- name    : GlobalTheory.DualCon.ProdGlue.hasRepAF_pi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:42:46.700506+00:00
-- url     : https://prove2.me/theorems/5fef58ce-123c-5153-b876-0d3868169458
-- title:
--   Prod Glue: has Rep AF pi
-- statement:
--   The Prod Glue construction uses the has Rep AF pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasProperSmoothDualRepOfFiniteProductAlgebras.lean#L77-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasProperSmoothDualRepOfFiniteProductAlgebras.lean#L77-L81

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_82.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCechPicardGlueFiniteDisjointCoverStatement
import Definitions.hex_b2.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionWhiskerLeftRangePreimageSndStatement
import Definitions.hex_2a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProperSmoothGeomConnectedSigmaDescDisjointCoverStatement
import Definitions.hex_07.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSetsInAffineOpenFiniteCoproductStatement
import Definitions.hex_25.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasProperSmoothDualRepresentativeFinAffineOfIsoStatement
import Definitions.hex_7d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecPiDisjointOpenCoverFactorsStatement
import Definitions.hex_94.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveLineBundleFamilyOfDisjointOpenPiecesStatement
import Definitions.hex_0c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointDisjointUnionRepresentingAdditiveFamiStatement
import Definitions.hex_28.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointDisjointUnionRepresentingFamilyUniqueStatement
import Definitions.hex_c1.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasProperSmoothDualRepOfFiniteProductAlgebras
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DualCon GlobalTheory.DualCon.ProdGlue

theorem GlobalTheory.DualCon.ProdGlue.hasRepAF_pi : ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ), IsAbelianScheme A → ∀ (n : ℕ) (D : Fin n → Type) [∀ i, CommRing (D i)] [∀ i, Algebra R (D i)], (∀ i, HasRepAF A g (Over.mk (spMap (algebraMap R (D i))))) → HasRepAF A g (Over.mk (spMap (algebraMap R (∀ i, D i)))) := by sorry
