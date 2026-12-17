-- Prove2me | Theorems.hex_cd.hex_12.Thm_GlobalTheory_DualPol_hasRepAF_of_relAmple
-- name    : GlobalTheory.DualPol.hasRepAF_of_relAmple
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:55:26.564871+00:00
-- url     : https://prove2.me/theorems/cd12e6e6-7f32-5c19-90e1-bfcff797df1e
-- title:
--   Dual Pol: has Rep AF of rel Ample
-- statement:
--   The Dual Pol construction uses the has Rep AF of rel Ample property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDualRepresentativeOfRelAmpleNoetherian.lean#L18-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDualRepresentativeOfRelAmpleNoetherian.lean#L18-L64

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_97.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientKernelPolarisationDescendedBundleStatement
import Definitions.hex_f0.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualPointEqOfQuotientFamilyIsoStatement
import Definitions.hex_28.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatCoverAdditiveFamilyEqLambdaStatement
import Definitions.hex_f0.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameLineBundleFamilyDescendsFlatSurjectiveQuasiCStatement
import Definitions.hex_40.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDualRepresentativeOfRelAmpleNoetherian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DualPol

theorem GlobalTheory.DualPol.hasRepAF_of_relAmple : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom → ∀ L : LB A.left, L.IsLB → Out.RelAmple A L → HasRepAF A g (𝟙_ _) := by sorry
