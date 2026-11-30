-- Prove2me | Theorems.hex_87.hex_04.Thm_LevelTowerAlt_gram_conj
-- name    : LevelTowerAlt.gram_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:54:40.835448+00:00
-- url     : https://prove2.me/theorems/8704ccdf-0c8c-50b8-a084-1f04979b1cbe
-- title:
--   Level Tower Alt: gram conj
-- statement:
--   The Level Tower Alt construction uses the gram conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/EmbEquivSymmApply.lean#L412-L417
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/EmbEquivSymmApply.lean#L412-L417

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  (R : RiemLat E g Λ)

theorem LevelTowerAlt.gram_conj {I : Submodule (𝓞 E) Λ} (hI : IsIsoSub R.form I) (s : 𝓞 E →+* ℂ) {v w : Λ} (hv : v ∈ I)
    (hw : w ∈ I) :
    R.ip (proj R.B ((starRingEnd ℂ).comp s) (R.P v)) (proj R.B ((starRingEnd ℂ).comp s) (R.P w)) =
      conj (R.ip (proj R.B s (R.P v)) (proj R.B s (R.P w))) := by sorry
