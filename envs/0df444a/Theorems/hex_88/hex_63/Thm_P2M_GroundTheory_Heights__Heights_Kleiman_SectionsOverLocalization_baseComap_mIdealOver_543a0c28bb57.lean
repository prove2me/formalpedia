-- Prove2me | Theorems.hex_88.hex_63.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_baseComap_mIdealOver_543a0c28bb57
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_baseComap_mIdealOver_543a0c28bb57
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:32:58.096967+00:00
-- url     : https://prove2.me/theorems/8863b897-96a7-5fac-aa2a-654b26360169
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization base Comap m Ideal Over 543a0c28bb57: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization base Comap m Ideal O
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization base Comap m Ideal Over 543a0c28bb57 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization base Comap m Ideal Over 543a0c28bb57 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MIdealOverOneBlockEq.lean#L83-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MIdealOverOneBlockEq.lean#L83-L99

import Mathlib
import Definitions.hex_31.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OneBlockPnPt
import Definitions.hex_d3.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemMIdealOverIff
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_7f.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPointDegreePos
import Definitions.hex_cf.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MIdealOverOneBlockEq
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mConeMapOver mIdealOver chartRingOver)
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_baseComap_mIdealOver_543a0c28bb57 (F : Type) [Field F] {K : Type} {ι : K → Type} {Ω' : Type} [Field Ω'] [Algebra F Ω']
    (w : (Σ k, ι k) → Ω') (k₀ : K) {N : ℕ} (e : ι k₀ ≃ Fin (N + 1)) :
    baseComap F k₀ e (mIdealOver F w) =
      mIdealOver F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec w k₀ ∘ e.symm)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«baseComap_mIdealOver» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_baseComap_mIdealOver_543a0c28bb57
