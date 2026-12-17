-- Prove2me | Theorems.hex_cd.hex_17.Thm_GlobalTheory_AbCohRing_fp_and_bc
-- name    : GlobalTheory.AbCohRing.fp_and_bc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:57:12.655319+00:00
-- url     : https://prove2.me/theorems/cd17418a-08b1-501c-b2a3-89425d84dfe3
-- title:
--   Ab Coh Ring: fp and bc
-- statement:
--   The Ab Coh Ring construction uses the fp and bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeStructureSheafCohomologyNoetherian.lean#L55-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeStructureSheafCohomologyNoetherian.lean#L55-L64

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeAndRelDimOfIsGrpPullback
import Definitions.hex_5b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeTorusCompare
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_76.hex_a0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SplitsAt
import Definitions.hex_a4.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StructureCohomologyResidueFieldFibreStatement
import Definitions.hex_c7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeSpecialFibreCohomologyLiftArtinianStatement
import Definitions.hex_bd.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalFunctionsConstantAfterBaseChangeOfAbelianSStatement
import Definitions.hex_d8.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgePropertyFromFibresStatement
import Definitions.hex_f9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupSelfZeroAbelianH1Statement
import Definitions.hex_c3.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyStructureSheafCohomologyAnyFieldStatement
import Definitions.hex_57.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeStructureSheafCohomologyNoetherian
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.AbCohRing

theorem GlobalTheory.AbCohRing.fp_and_bc (R : Type) [CommRing R] [IsNoetherianRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ)
    (hA : IsAbelianScheme A) (hg : SmoothOfRelativeDimension g A.hom) :
    (Module.Finite R (HO1 A.hom) ∧ Module.Projective R (HO1 A.hom)) ∧
      (Module.Finite R (HO2 A.hom) ∧ Module.Projective R (HO2 A.hom)) ∧ StructureSheafH1BaseChange A.hom ∧ StructureSheafH2BaseChange A.hom := by sorry
