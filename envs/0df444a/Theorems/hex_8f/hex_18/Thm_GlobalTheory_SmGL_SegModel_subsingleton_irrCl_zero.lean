-- Prove2me | Theorems.hex_8f.hex_18.Thm_GlobalTheory_SmGL_SegModel_subsingleton_irrCl_zero
-- name    : GlobalTheory.SmGL.SegModel.subsingleton_irrCl_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:01:51.490125+00:00
-- url     : https://prove2.me/theorems/8f184c39-f7de-519d-95ae-12a80a35735e
-- title:
--   Seg Model: subsingleton irr Cl zero
-- statement:
--   The Seg Model construction uses the subsingleton irr Cl zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/SubsingletonIrrClZero.lean#L14-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/SubsingletonIrrClZero.lean#L14-L30

import Mathlib
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_a6.hex_40.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SubsingletonIrrClZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.SegModel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
omit [ValuativeRel k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.SmGL.SegModel.subsingleton_irrCl_zero : Subsingleton (IrrCl (GL (Fin 0) k)) := by sorry
