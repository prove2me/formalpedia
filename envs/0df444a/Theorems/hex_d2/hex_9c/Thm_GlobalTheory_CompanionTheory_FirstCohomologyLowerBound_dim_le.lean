-- Prove2me | Theorems.hex_d2.hex_9c.Thm_GlobalTheory_CompanionTheory_FirstCohomologyLowerBound_dim_le
-- name    : GlobalTheory.CompanionTheory.FirstCohomologyLowerBound.dim_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:34:01.115681+00:00
-- url     : https://prove2.me/theorems/d29c06fa-346e-5c42-a635-754377b11bc8
-- title:
--   First Cohomology Lower Bound: dim le
-- statement:
--   The First Cohomology Lower Bound construction uses the dim le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FirstCohomologyDimensionLowerBound.lean#L16-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FirstCohomologyDimensionLowerBound.lean#L16-L33

import Mathlib
import Definitions.hex_c7.hex_02.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_H1DimGeAbelianDim
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_ef.hex_6a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_AbelianSchemeSpreadsOverLocalization
import Definitions.hex_9c.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitelyManySectionsPointsClosedStatement
import Definitions.hex_c1.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StalkIdealRepresentsClosedSubschemeStatement
import Definitions.hex_6f.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TrivialLocusRepresentsTrivialityStatement
import Definitions.hex_d0.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedFibreStructureCohomologyFiniteStatement
import Definitions.hex_1d.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FirstCohomologyDimensionLowerBound
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d4.hex_90.Thm_GlobalTheory_FewZeros_dim_le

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

theorem GlobalTheory.CompanionTheory.FirstCohomologyLowerBound.dim_le (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (g n : ℕ) (hg : ringKrullDim R = g)
    (I : Ideal R) (hne : I ≠ ⊤) (hI : ∀ q : Ideal R, q.IsPrime → I ≤ q → q = IsLocalRing.maximalIdeal R)
    (f : Fin n → R) (hf : Ideal.span (Set.range f) = I) : g ≤ n := by sorry
