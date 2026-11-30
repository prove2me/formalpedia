-- Prove2me | Theorems.hex_67.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locAt_ratio_66b9c4029f0f
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locAt_ratio_66b9c4029f0f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:36:31.885193+00:00
-- url     : https://prove2.me/theorems/671be21d-0f8e-54f4-b06d-b1b84179c5ac
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization loc At ratio 66b9c4029f0f: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization loc At ratio 66b9c4029f0f
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization loc At ratio 66b9c4029f0f construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization loc At ratio 66b9c4029f0f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/LocAtRatio.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/LocAtRatio.lean#L20-L26

import Mathlib
import Definitions.hex_69.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreTail
import Definitions.hex_fb.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MConeMapOverBaseRename
import Definitions.hex_27.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_LocAtRatio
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver)
noncomputable section
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] {K' : Type} [Field K'] [Algebra k K']
  {N : ℕ} {x : Fin (N + 1) → Ω} {x' : Fin (N + 1) → K'}
  (hsp : Kleiman.primeOf (S := k) x ≤ Kleiman.primeOf (S := k) x')
include hsp

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locAt_ratio_66b9c4029f0f {c : Fin (N + 1)} (hc : x' c ≠ 0) (a : Fin (N + 1)) :
    x a / x c ∈ Kleiman.locAt k x x' ∧ Kleiman.redAt k x x' (x a / x c) = x' a / x' c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«locAt_ratio» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locAt_ratio_66b9c4029f0f
