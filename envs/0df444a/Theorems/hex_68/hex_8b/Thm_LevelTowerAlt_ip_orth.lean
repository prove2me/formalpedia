-- Prove2me | Theorems.hex_68.hex_8b.Thm_LevelTowerAlt_ip_orth
-- name    : LevelTowerAlt.ip_orth
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:54:39.613022+00:00
-- url     : https://prove2.me/theorems/688b75d6-4b7f-5b6c-834c-2fc14b09ea51
-- title:
--   Level Tower Alt: ip orth
-- statement:
--   The Level Tower Alt construction uses the ip orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/EmbEquivSymmApply.lean#L392-L398
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/EmbEquivSymmApply.lean#L392-L398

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

theorem LevelTowerAlt.ip_orth {s s' : 𝓞 E →+* ℂ} (h : s ≠ s') {x y : Fin g → ℂ} (hx : x ∈ eigSp R.B s)
    (hy : y ∈ eigSp R.B s') : R.ip x y = 0 := by sorry
