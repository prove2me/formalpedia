-- Prove2me | Theorems.hex_c8.hex_64.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_chartRing_blockVec_iff_f2b5d7a407b5
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_chartRing_blockVec_iff_f2b5d7a407b5
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:36:13.445134+00:00
-- url     : https://prove2.me/theorems/c8647f07-3a9d-5b7f-ac2e-67e92b649b31
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem chart Ring block Vec iff f2b5d7a407b5: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem chart Ring
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem chart Ring block Vec iff f2b5d7a407b5 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem chart Ring block Vec iff f2b5d7a407b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MemChartRingBlockVecIff.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MemChartRingBlockVecIff.lean#L21-L28

import Mathlib
import Definitions.hex_1e.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisTail
import Definitions.hex_97.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerFurther
import Definitions.hex_cb.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemChartRingBlockVecIff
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver chartRingOver mConeMapOver)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_chartRing_blockVec_iff_f2b5d7a407b5 {S : Type} [CommRing S] {K : Type} {ι : K → Type} {Ω : Type} [Field Ω]
    [Algebra S Ω] (z : (Σ k, ι k) → Ω) (k₀ : K) (j : ι k₀) (u : Ω) :
    u ∈ chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec z k₀)) (fun _ => j) ↔
      ∃ P : MvPolynomial (Σ _ : Unit, ι k₀) S,
        aeval (fun v : (Σ _ : Unit, ι k₀) => z ⟨k₀, v.2⟩ / z ⟨k₀, j⟩) P = u := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mem_chartRing_blockVec_iff» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_chartRing_blockVec_iff_f2b5d7a407b5
