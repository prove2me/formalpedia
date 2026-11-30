-- Prove2me | Theorems.hex_99.hex_90.Thm_LateralTheory_E_FibCovPf_qaic_of_iso
-- name    : LateralTheory.E.FibCovPf.qaic_of_iso
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:53:56.968951+00:00
-- url     : https://prove2.me/theorems/9990e366-6dea-5bc4-9911-b3190cf05195
-- title:
--   Fib Cov Pf: qaic of iso
-- statement:
--   The Fib Cov Pf construction uses the qaic of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FibCovPf.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FibCovPf.lean#L10-L12

import Definitions.hex_b1.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_LineHighPf
import Definitions.hex_38.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_FibCovPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.FibCovPf
open LateralTheory.E.t_E2Cut LateralTheory.E.LineHighPf

theorem LateralTheory.E.FibCovPf.qaic_of_iso {q : ℕ} {W W' : Scheme.{0}} (e : W ≅ W') (h : QAIC q W') : QAIC q W := by sorry
