-- Prove2me | Theorems.hex_8c.hex_c0.Thm_GroundTheory_Automorphic_GJStandardL_isOpenEmbedding_val_infiniteAdelicGL
-- name    : GroundTheory.Automorphic.GJStandardL.isOpenEmbedding_val_infiniteAdelicGL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T23:15:01.474691+00:00
-- url     : https://prove2.me/theorems/8cc02736-7bb9-5e6f-b7c3-f8b1696129dd
-- title:
--   GJStandard L: is Open Embedding val infinite Adelic GL
-- statement:
--   The GJStandard L construction uses the is Open Embedding val infinite Adelic GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLBump.lean#L125-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLBump.lean#L125-L155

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
variable (K n)

theorem GroundTheory.Automorphic.GJStandardL.isOpenEmbedding_val_infiniteAdelicGL :
    IsOpenEmbedding (Units.val : AdelicGLn.InfiniteAdelicGL K n → Matrix (Fin n) (Fin n) (InfiniteAdeleRing K)) := by sorry
