-- Prove2me | Theorems.hex_94.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_finrank_sectionsOver_eq_H0_ef51caa9afc0
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_finrank_sectionsOver_eq_H0_ef51caa9afc0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:43:30.421256+00:00
-- url     : https://prove2.me/theorems/94ee2842-0423-55cb-a966-a86b1b70081c
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization finrank sections Over eq H0 ef51caa9afc0: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization finrank sections
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization finrank sections Over eq H0 ef51caa9afc0 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization finrank sections Over eq H0 ef51caa9afc0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/FinrankSectionsOverEqH0.lean#L21-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/FinrankSectionsOverEqH0.lean#L21-L33

import Mathlib
import Definitions.hex_1d.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideExtra
import Definitions.hex_a0.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreFurther
import Definitions.hex_ee.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraSide
import Definitions.hex_11.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestExtra
import Definitions.hex_d1.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeMIdealOverGraph
import Definitions.hex_ec.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_FinrankSectionsOverEqH0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial Filter
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver mIdealOver cechHc cechZc cechBc quotPart GlobalSectionsComparisonStatement)
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_finrank_sectionsOver_eq_H0_ef51caa9afc0 (hB : GlobalSectionsComparisonStatement) {F : Type} [Field F] {K : Type} [Fintype K] [LinearOrder K]
    {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)] {Ω : Type} [Field Ω] [Algebra F Ω]
    (y : (Σ k, ι k) → Ω) (hy : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0) (n : K → ℤ) :
    Module.finrank F (secOver F y n) = Module.finrank F (cechHc ι (quotPart F (mIdealOver F y)) n 0) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«finrank_sectionsOver_eq_H0» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_finrank_sectionsOver_eq_H0_ef51caa9afc0
