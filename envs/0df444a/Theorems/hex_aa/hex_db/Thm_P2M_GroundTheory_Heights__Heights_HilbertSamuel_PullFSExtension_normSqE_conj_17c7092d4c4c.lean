-- Prove2me | Theorems.hex_aa.hex_db.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_normSqE_conj_17c7092d4c4c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_normSqE_conj_17c7092d4c4c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:02:47.099865+00:00
-- url     : https://prove2.me/theorems/aadb7177-b237-5165-b903-4a797e392538
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Pull FSExtension norm Sq E conj 17c7092d4c4c: P2 M Ground Theory Heights  Heights Hilbert Samuel Pull FSExtension norm Sq E conj 17c7092d4c4c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Pull FSExtension norm Sq E conj 17c7092d4c4c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Pull FSExtension norm Sq E conj 17c7092d4c4c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullFSExtension.lean#L59-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullFSExtension.lean#L59-L61

import Mathlib
import Definitions.hex_f0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFSExtension
import Definitions.hex_68.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameBasePtFree
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_af.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFSExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4 ProjLine
open scoped Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PullFSExtension

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_normSqE_conj_17c7092d4c4c {J : Type} [Fintype J] (z : J → ℂ) :
    normSqE (fun i => (starRingEnd ℂ) (z i)) = normSqE z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PullFSExtension».«normSqE_conj» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_normSqE_conj_17c7092d4c4c
