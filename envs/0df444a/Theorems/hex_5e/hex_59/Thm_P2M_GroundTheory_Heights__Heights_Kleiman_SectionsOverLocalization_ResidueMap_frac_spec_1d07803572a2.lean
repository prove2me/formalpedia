-- Prove2me | Theorems.hex_5e.hex_59.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ResidueMap_frac_spec_1d07803572a2
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ResidueMap_frac_spec_1d07803572a2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:42:26.056376+00:00
-- url     : https://prove2.me/theorems/5e599153-f683-48e0-b4ab-76c98480e196
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Residue Map frac spec 1d07803572a2: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Residue Map frac spec
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Residue Map frac spec 1d07803572a2 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Residue Map frac spec 1d07803572a2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MConeMapOverOfIsMultiHomog.lean#L190-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MConeMapOverOfIsMultiHomog.lean#L190-L194

import Mathlib
import Definitions.hex_9a.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestTail
import Definitions.hex_56.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsMonomialNotMem
import Definitions.hex_b0.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MConeMapOverOfIsMultiHomog
import Theorems.hex_d9.hex_34.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbEventuallyPoly_isMultiHomog_X_410350c0267f
import Theorems.hex_85.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isMultiHomog_X
import Theorems.hex_39.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isMultiHomog_add
import Theorems.hex_fc.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isMultiHomog_mul
import Theorems.hex_c0.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isMultiHomog_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver chartRingOver)
open ReciprocityTheory.ChartRestriction.G.Geo (MRingOver IsMultiHomog)
open ReciprocityTheory.ChartRestriction.G.AI.I1 (isMultiHomog_mul isMultiHomog_add isMultiHomog_X isMultiHomog_one)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.ResidueMap
variable {F : Type} [Field F] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] [Algebra F Ω]
variable {K' : Type} [Field K'] [Algebra F K']

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ResidueMap_frac_spec_1d07803572a2 {y : (Σ k, ι k) → Ω} {y' : (Σ k, ι k) → K'} (hle : mIdealOver F y ≤ mIdealOver F y')
    {f g : MRingOver F ι} {n : K → ℕ} (hf : IsMultiHomog f n) (hg : IsMultiHomog g n)
    (hg' : aeval y' g ≠ 0) (x : Ω) (hx : x = aeval y f / aeval y g) :
    ∃ h : x ∈ locR hle, sigma hle ⟨x, h⟩ = aeval y' f / aeval y' g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«ResidueMap».«frac_spec» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ResidueMap_frac_spec_1d07803572a2
