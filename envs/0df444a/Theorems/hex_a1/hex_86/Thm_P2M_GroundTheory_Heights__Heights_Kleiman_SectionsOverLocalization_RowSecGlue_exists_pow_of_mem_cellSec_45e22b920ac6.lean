-- Prove2me | Theorems.hex_a1.hex_86.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSecGlue_exists_pow_of_mem_cellSec_45e22b920ac6
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSecGlue_exists_pow_of_mem_cellSec_45e22b920ac6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:33:49.745257+00:00
-- url     : https://prove2.me/theorems/a1866067-e8a6-4c88-aca7-d4bea98583cd
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sec Glue exists pow of mem cell Sec 45e22b920ac6: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sec Glue exists pow of mem cell Sec 45e22b920ac6 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sec Glue exists pow of mem cell Sec 45e22b920ac6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsPowOfMemCellSec.lean#L92-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsPowOfMemCellSec.lean#L92-L164

import Mathlib
import Definitions.hex_34.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideTer
import Definitions.hex_2c.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsPowOfMemCellSec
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
open ReciprocityTheory.ChartRestriction.G.Geo (MRingOver IsMultiHomog)
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver chartRingOver cellMon)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RowSecGlue
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  [Algebra S Ω]
variable [LinearOrder K] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSecGlue_exists_pow_of_mem_cellSec_45e22b920ac6 (y : (Σ k, ι k) → Ω) (k₀ : K) {N : ℕ} (e : ι k₀ ≃ Fin (N + 1)) (γ : K → ℤ)
    (J : Kleiman.Chart (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm)) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {z : Ω}
    (hz : z ∈ cellSec S y γ (baseCell k₀ e J.1 fun k => {c k})) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, Kleiman.xProd J ^ n * z *
      ∏ k, y ⟨k, c k⟩ ^ (-(γ + ((n * J.1.card : ℕ) : ℤ) • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀) k) ∈ chartRingOver S y c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«RowSecGlue».«exists_pow_of_mem_cellSec» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSecGlue_exists_pow_of_mem_cellSec_45e22b920ac6
