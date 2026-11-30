-- Prove2me | Theorems.hex_bb.hex_fb.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_bo_chain
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.bo_chain
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:02:39.792813+00:00
-- url     : https://prove2.me/theorems/bbfbbe51-93f9-537f-b663-dfaa83a90dc6
-- title:
--   Chart: bo chain
-- statement:
--   The Chart construction uses the bo chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafWLocPf.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafWLocPf.lean#L44-L46

import Definitions.hex_f4.hex_97.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCovPf
import Definitions.hex_8f.hex_02.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart

theorem LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.bo_chain {N k m : ℕ} {U : Scheme.{0}} (c : ComposableArrows (Vec N k U) m) (a : Fin (m + 1)) (i : Fin N) :
    U.basicOpen ((c.obj a).1 i) = U.basicOpen ((c.obj 0).1 i) := by sorry
