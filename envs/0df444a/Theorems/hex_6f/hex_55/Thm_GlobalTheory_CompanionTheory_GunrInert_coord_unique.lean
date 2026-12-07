-- Prove2me | Theorems.hex_6f.hex_55.Thm_GlobalTheory_CompanionTheory_GunrInert_coord_unique
-- name    : GlobalTheory.CompanionTheory.GunrInert.coord_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:26:36.971577+00:00
-- url     : https://prove2.me/theorems/6f557b38-aaf1-5e2a-8d16-e6a4575add88
-- title:
--   Gunr Inert: coord unique
-- statement:
--   The Gunr Inert construction uses the coord unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedQuadraticConditionFive.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedQuadraticConditionFive.lean#L17-L22

import Mathlib
import Definitions.hex_b6.hex_90.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_QuadAtOf
import Definitions.hex_23.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalEndomorphisms_HenselRoot
import Definitions.hex_e9.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUTr
import Definitions.hex_1c.hex_76.Def_GroundTheory_GlobalFields_IdeleGroups_InfiniteProjInfiniteEmbeddingOfNe
import Definitions.hex_ab.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticConditionFive
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GunrInert
open PositivityTheory.PfSWUS.Loc
variable {K A : Type} [NormedField K] [IsUltrametricDist K] [CommRing A] [Algebra K A]

theorem GlobalTheory.CompanionTheory.GunrInert.coord_unique {Δ : A}
    (hind : ∀ X Y : K, algebraMap K A X + algebraMap K A Y * Δ = 0 → X = 0 ∧ Y = 0) {X Y X' Y' : K}
    (h : algebraMap K A X + algebraMap K A Y * Δ = algebraMap K A X' + algebraMap K A Y' * Δ) :
    X = X' ∧ Y = Y' := by sorry
