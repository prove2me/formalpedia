-- Prove2me | Theorems.hex_87.hex_11.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mIdealOver_le_baseComap_64fe5674b8ab
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mIdealOver_le_baseComap_64fe5674b8ab
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:37:26.506134+00:00
-- url     : https://prove2.me/theorems/87112ffe-999b-5281-a0bf-010e841e1200
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Ideal Over le base Comap 64fe5674b8ab: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Ideal Over le b
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Ideal Over le base Comap 64fe5674b8ab construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Ideal Over le base Comap 64fe5674b8ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsMultiProjPrimeBaseComap.lean#L27-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsMultiProjPrimeBaseComap.lean#L27-L45

import Mathlib
import Definitions.hex_e8.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_BaseComap
import Definitions.hex_b0.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherFurther
import Definitions.hex_31.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OneBlockPnPt
import Definitions.hex_df.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_ContractRelevant
import Definitions.hex_bc.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeBaseComap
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
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mIdealOver_le_baseComap_64fe5674b8ab (F : Type) [Field F] {K : Type} {ι : K → Type} {Ω : Type} [Field Ω]
    [Algebra F Ω] (y : (Σ k, ι k) → Ω) (k₀ : K) {N : ℕ} (e : ι k₀ ≃ Fin (N + 1)) {x : Fin (N + 1) → Ω}
    (hx : x = IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm) {W : Ideal (NumbersDVR.MRing ι F)}
    (hW : mIdealOver F y ≤ W) : mIdealOver F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) ≤ baseComap F k₀ e W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mIdealOver_le_baseComap» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mIdealOver_le_baseComap_64fe5674b8ab
