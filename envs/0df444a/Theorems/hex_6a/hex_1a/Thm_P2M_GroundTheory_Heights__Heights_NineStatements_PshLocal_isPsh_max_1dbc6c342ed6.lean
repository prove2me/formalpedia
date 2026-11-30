-- Prove2me | Theorems.hex_6a.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_PshLocal_isPsh_max_1dbc6c342ed6
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_PshLocal_isPsh_max_1dbc6c342ed6
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:47:46.151014+00:00
-- url     : https://prove2.me/theorems/6a1a95c7-7ba5-58ff-9938-038b39eb4b6e
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Psh Local is Psh max 1dbc6c342ed6: P2 M Ground Theory Heights  Heights Nine Statements Psh Local is Psh max 1dbc6c342ed6
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Psh Local is Psh max 1dbc6c342ed6 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Psh Local is Psh max 1dbc6c342ed6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PPshLocal.lean#L26-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PPshLocal.lean#L26-L36

import Mathlib
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_f7.hex_db.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExtB
import Definitions.hex_ca.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StPshLocal
import Definitions.hex_f8.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PPshLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open ReciprocityTheory.AnForm.A
open MeasureTheory Metric Filter Topology Set Real
noncomputable section
variable {D : ℕ} {U : Set (Fin D → ℂ)} {φ : (Fin D → ℂ) → ℝ}

theorem P2M_GroundTheory_Heights__Heights_NineStatements_PshLocal_isPsh_max_1dbc6c342ed6 {W : Set (Fin D → ℂ)} (h : IsPsh W φ) (a : ℝ) :
    IsPsh W (fun x => max (φ x) a) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«PshLocal».«isPsh_max» := P2M_GroundTheory_Heights__Heights_NineStatements_PshLocal_isPsh_max_1dbc6c342ed6
