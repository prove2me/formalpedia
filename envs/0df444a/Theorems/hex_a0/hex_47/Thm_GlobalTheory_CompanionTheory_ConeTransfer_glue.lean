-- Prove2me | Theorems.hex_a0.hex_47.Thm_GlobalTheory_CompanionTheory_ConeTransfer_glue
-- name    : GlobalTheory.CompanionTheory.ConeTransfer.glue
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:50:24.647666+00:00
-- url     : https://prove2.me/theorems/a0473fa1-ca1b-5467-8237-13a575496c94
-- title:
--   Cone Transfer: glue
-- statement:
--   The Cone Transfer construction uses the glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProjectiveChartAffineCoords.lean#L81-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProjectiveChartAffineCoords.lean#L81-L93

import Mathlib
import Definitions.hex_90.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ConeSite
import Definitions.hex_d9.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ZeroC
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_04.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartRestrictPullBijective
import Definitions.hex_e5.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningFiltrationIsFil
import Definitions.hex_be.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepresentativeRestrict
import Definitions.hex_b9.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCupListRepresentative
import Definitions.hex_9d.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitLogRepresentativeCompat
import Definitions.hex_a8.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FilteredCochainExtendOfSurjective
import Definitions.hex_1f.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TopRepresentativeAdd
import Definitions.hex_2a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueTopGradedRep
import Definitions.hex_96.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TopGradedRepRestrict
import Definitions.hex_b8.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TopGradedRepDerivationCompat
import Definitions.hex_a4.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TopGradedRepOpenCompat
import Definitions.hex_75.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjectiveChartAffineCoords
import Theorems.hex_da.hex_fc.Thm_CrystallineSemistableComparison_B_ClD_e2
import Theorems.hex_c8.hex_99.Thm_CrystallineSemistableComparison_B_ClD_hi
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeTransfer

theorem GlobalTheory.CompanionTheory.ConeTransfer.glue {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] (F : C ⥤ ModuleCat.{0} R) {ι : Type} [Fintype ι]
    {Q P : ObjectProperty C} (A B : ι → ObjectProperty C) (h : P ≤ Q) (hA : ∀ j, Q ≤ A j) (hB : ∀ j, B j ≤ A j)
    (hP : ∀ j, P ≤ B j) (m : ℕ) (hi : Function.Injective ((resU F h).pull m))
    (c0 : HU F P m) (c x : HU F Q m) (ω' : ∀ j, HU F (A j) m) (ω : ∀ j, HU F (B j) m)
    (hω : ∀ j, (resU F (hB j)).pull m (ω' j) = ω j) (e0 : c0 = (resU F h).pull m c)
    (e2 : c0 - ∑ j, (resU F (hP j)).pull m (ω j) = (resU F h).pull m x) :
    c = ∑ j, (resU F (hA j)).pull m (ω' j) + x := by sorry
