-- Prove2me | Theorems.hex_8f.hex_d1.Thm_LateralTheory_E_ChernCocycleEdgeCoboundary_sec_dd
-- name    : LateralTheory.E.ChernCocycleEdgeCoboundary.sec_dd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:54:26.218101+00:00
-- url     : https://prove2.me/theorems/8fd180ae-c6af-57b0-b00b-b7749a4b0e05
-- title:
--   Chern Cocycle Edge Coboundary: sec dd
-- statement:
--   The Chern Cocycle Edge Coboundary construction uses the sec dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassCocycleFirst.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassCocycleFirst.lean#L10-L15

import Definitions.hex_89.hex_cc.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassEvaluation
import Definitions.hex_31.hex_fe.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassCocycleFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ChernCocycleEdgeCoboundary
open LateralTheory.E.ChernClassRootLocalization

theorem LateralTheory.E.ChernCocycleEdgeCoboundary.sec_dd (q : ℕ) {V : Scheme.{0}} (y : Sec ((res _ (tw q 1)).X 0) V) :
    Sec.map ((res _ (tw q 1)).d 1 2) (Sec.map ((res _ (tw q 1)).d 0 1) y) = 0 := by sorry
