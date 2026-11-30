-- Prove2me | Theorems.hex_7e.hex_27.Thm_GlobalTheory_ThK_Dbl_Contin_inSpan_iff_mem_span
-- name    : GlobalTheory.ThK.Dbl.Contin.inSpan_iff_mem_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:33:13.456852+00:00
-- url     : https://prove2.me/theorems/7e271386-da29-4c2d-91fd-dcaf0ed43962
-- title:
--   Contin: in Span iff mem span
-- statement:
--   The Contin construction uses the in Span iff mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinsetSeparating.lean#L28-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinsetSeparating.lean#L28-L49

import Mathlib
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ee.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetSeparating
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Contin

theorem GlobalTheory.ThK.Dbl.Contin.inSpan_iff_mem_span {G : Type} [Mul G] (f f' w w' : G → ℂ) :
    InSpan f f' w w' ↔ (w, w') ∈ Submodule.span ℂ
      (Set.range fun y : G => ((fun h => f (h * y)), (fun h => f' (h * y)))) := by sorry
