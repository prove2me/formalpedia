-- Prove2me | Theorems.hex_da.hex_45.Thm_GlobalTheory_T_abelianScheme_structureSheafCohomology_noetherian
-- name    : GlobalTheory.T.abelianScheme_structureSheafCohomology_noetherian
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:28:55.187043+00:00
-- url     : https://prove2.me/theorems/da45be37-26e1-5a2f-8d85-8273bb8d758b
-- title:
--   T: abelian Scheme structure Sheaf Cohomology noetherian
-- statement:
--   The T construction uses the abelian Scheme structure Sheaf Cohomology noetherian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeStructureSheafCohomologyNoetherianStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeStructureSheafCohomologyNoetherianStatement.lean#L11-L12

import Mathlib
import Definitions.hex_57.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeStructureSheafCohomologyNoetherian
import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_d5.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeStructureSheafCohomologyNoetherianStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.abelianScheme_structureSheafCohomology_noetherian : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom → FP R (HO1 A.hom) g ∧ WedgeO (OAff A.hom) ∧ StructureSheafH1BaseChange A.hom ∧ StructureSheafH2BaseChange A.hom := by sorry
