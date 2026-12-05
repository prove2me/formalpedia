-- Prove2me | Theorems.hex_90.hex_d3.Thm_GroundTheory_Automorphic_GJStandardL_continuous_archAbsDet
-- name    : GroundTheory.Automorphic.GJStandardL.continuous_archAbsDet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T22:54:17.679129+00:00
-- url     : https://prove2.me/theorems/90d30d94-27c4-504c-a4b8-75382973fefe
-- title:
--   GJStandard L: continuous arch Abs Det
-- statement:
--   The GJStandard L construction uses the continuous arch Abs Det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLBump.lean#L186-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLBump.lean#L186-L191

import Mathlib
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
import Definitions.hex_38.hex_b6.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLBump
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology Metric IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing SchwartzMap Classical ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJStandardL.continuous_archAbsDet : Continuous (archAbsDet (K := K) (n := n)) := by sorry
