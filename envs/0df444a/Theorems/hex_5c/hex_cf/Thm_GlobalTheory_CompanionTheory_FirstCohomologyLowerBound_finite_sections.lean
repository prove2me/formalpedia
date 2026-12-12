-- Prove2me | Theorems.hex_5c.hex_cf.Thm_GlobalTheory_CompanionTheory_FirstCohomologyLowerBound_finite_sections
-- name    : GlobalTheory.CompanionTheory.FirstCohomologyLowerBound.finite_sections
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:34:34.067835+00:00
-- url     : https://prove2.me/theorems/5ccfd3e0-e548-5b0f-b491-e6ef002193ff
-- title:
--   First Cohomology Lower Bound: finite sections
-- statement:
--   The First Cohomology Lower Bound construction uses the finite sections property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FirstCohomologyDimensionLowerBound.lean#L72-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FirstCohomologyDimensionLowerBound.lean#L72-L82

import Mathlib
import Definitions.hex_c7.hex_02.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_H1DimGeAbelianDim
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_ef.hex_6a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_AbelianSchemeSpreadsOverLocalization
import Definitions.hex_9c.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitelyManySectionsPointsClosedStatement
import Definitions.hex_c1.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StalkIdealRepresentsClosedSubschemeStatement
import Definitions.hex_6f.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TrivialLocusRepresentsTrivialityStatement
import Definitions.hex_d0.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedFibreStructureCohomologyFiniteStatement
import Definitions.hex_1d.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FirstCohomologyDimensionLowerBound
import Theorems.hex_82.hex_eb.Thm_GlobalTheory_AmpleStabTorsion_finite_sections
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual
set_option autoImplicit false
noncomputable section
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FirstCohomologyLowerBound

theorem GlobalTheory.CompanionTheory.FirstCohomologyLowerBound.finite_sections (hK : PositivityTheory.ObstructionTrivialLocus.KFinite) (k : Type) [Field k] [IsAlgClosed k] (A : Over (Sp k)) [GrpObj A]
    (hA : IsAbelianScheme A) (L : LB A.left) (hL : L.IsLB) (hamp : Out.RelAmple A L) (Z : Over (Sp k)) (i : Z ⟶ A)
    (h : PositivityTheory.ObstructionTrivialLocus.IsTrivLocus A (abelian₂ A L) i) : Set.Finite {σ : Sp k ⟶ Z.left | σ ≫ Z.hom = 𝟙 _} := by sorry
