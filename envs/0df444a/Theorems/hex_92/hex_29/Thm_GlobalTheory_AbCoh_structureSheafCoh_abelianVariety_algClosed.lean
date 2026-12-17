-- Prove2me | Theorems.hex_92.hex_29.Thm_GlobalTheory_AbCoh_structureSheafCoh_abelianVariety_algClosed
-- name    : GlobalTheory.AbCoh.structureSheafCoh_abelianVariety_algClosed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:55:08.091778+00:00
-- url     : https://prove2.me/theorems/9229dec8-8e8e-5073-a22b-7b4be744ecde
-- title:
--   Ab Coh: structure Sheaf Coh abelian Variety alg Closed
-- statement:
--   The Ab Coh construction uses the structure Sheaf Coh abelian Variety alg Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StructureSheafCohomologyAbelianVarietyAlgClosed.lean#L33-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StructureSheafCohomologyAbelianVarietyAlgClosed.lean#L33-L47

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_22.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyH1AxesPrimitiveRankStatement
import Definitions.hex_b6.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechCohomologyStructureSheafIsoStatement
import Definitions.hex_62.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechCohomologyTrivialBundleAbelianStatement
import Definitions.hex_24.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyWedgeNoPrimitiveH2Statement
import Definitions.hex_8e.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StructureSheafCohomologyAbelianVarietyAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.AbLaw GlobalTheory.CatCoh GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbCoh

theorem GlobalTheory.AbCoh.structureSheafCoh_abelianVariety_algClosed :
    ∀ (K : Type) [Field K] [IsAlgClosed K] (A : Over (Sp K)) [GrpObj A] (g : ℕ),
      IsAbelianScheme A → SmoothOfRelativeDimension g A.hom →
      Module.Finite K (HO1 A.hom) ∧ Module.finrank K (HO1 A.hom) = g ∧
        GlobalTheory.AbCoh.WedgeO (OAff A.hom) ∧ GlobalTheory.AbCoh.NoPrimitiveStructureSheafH2 A ∧ GlobalTheory.AbCoh.AxesVanishingStructureSheafDegOne A := by sorry
