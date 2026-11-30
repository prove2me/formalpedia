-- Prove2me | Theorems.hex_ca.hex_cf.Thm_LevelTowerAlt_Bdd_limsup_add_tendsto
-- name    : LevelTowerAlt.Bdd.limsup_add_tendsto
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:51:36.222526+00:00
-- url     : https://prove2.me/theorems/cacfb16b-9bec-5d35-951c-525b98457da3
-- title:
--   Bdd: limsup add tendsto
-- statement:
--   The Bdd construction uses the limsup add tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/LimsupAddTendsto.lean#L117-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/LimsupAddTendsto.lean#L117-L127

import Mathlib
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_77.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_GlueCharts
import Definitions.hex_cc.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PhiISemipositive
import Definitions.hex_f6.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlurisubharmonicLocalStatement
import Definitions.hex_81.hex_be.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LimsupAddTendsto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Metric Set
open ReciprocityTheory.AnForm.A (IsPsh coordDiv limsupExt molli shrink polyMax)
open LevelTowerAlt LevelTowerAlt.Bdd

theorem LevelTowerAlt.Bdd.limsup_add_tendsto {α : Type} {l : Filter α} [l.NeBot] {q g : α → ℝ} {a C : ℝ} (hq : Tendsto q l (𝓝 a))
    (hg : ∀ᶠ x in l, |g x| ≤ C) : limsup (fun x => q x + g x) l = a + limsup g l := by sorry
