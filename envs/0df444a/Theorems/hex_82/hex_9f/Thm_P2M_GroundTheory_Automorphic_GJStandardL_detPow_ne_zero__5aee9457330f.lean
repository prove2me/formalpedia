-- Prove2me | Theorems.hex_82.hex_9f.Thm_P2M_GroundTheory_Automorphic_GJStandardL_detPow_ne_zero__5aee9457330f
-- name    : P2M_GroundTheory_Automorphic_GJStandardL_detPow_ne_zero__5aee9457330f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:46:15.290869+00:00
-- url     : https://prove2.me/theorems/829f85b7-44b4-548b-b4f1-6dbec5e5bf19
-- title:
--   P2 M Ground Theory Automorphic GJStandard L det Pow ne zero  5aee9457330f: P2 M Ground Theory Automorphic GJStandard L det Pow ne zero  5aee9457330f
-- statement:
--   The P2 M Ground Theory Automorphic GJStandard L det Pow ne zero  5aee9457330f construction uses the P2 M Ground Theory Automorphic GJStandard L det Pow ne zero  5aee9457330f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLPartial.lean#L95-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLPartial.lean#L95-L99

import Mathlib
import Definitions.hex_fd.hex_a4.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLEuler
import Definitions.hex_7a.hex_7b.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsSiegel
import Definitions.hex_95.hex_c9.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLPartial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem P2M_GroundTheory_Automorphic_GJStandardL_detPow_ne_zero__5aee9457330f {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (g : GL (Fin n) F) (s : ℂ) : detPow g s ≠ 0 := by sorry

alias «GroundTheory».«Automorphic».«GJStandardL».«detPow_ne_zero'» := P2M_GroundTheory_Automorphic_GJStandardL_detPow_ne_zero__5aee9457330f
