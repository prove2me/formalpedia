-- Prove2me | Theorems.hex_d1.hex_7b.Thm_LateralTheory_E_FibClosedPf_fibQCQS
-- name    : LateralTheory.E.FibClosedPf.fibQCQS
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:54:35.671426+00:00
-- url     : https://prove2.me/theorems/d17b1596-5f61-4700-9ccf-0536bfe36abe
-- title:
--   Fib Closed Pf: fib QCQS
-- statement:
--   The Fib Closed Pf construction uses the fib QCQS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FibClosedPf.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FibClosedPf.lean#L39-L42

import Definitions.hex_5e.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_FibClosed
import Definitions.hex_55.hex_b3.Def_Development_EtaleCohomology_EtaleSheaves_FibClosedPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.FibPf
open LateralTheory LateralTheory.E LateralTheory.E.FibClosedPf

theorem LateralTheory.E.FibClosedPf.fibQCQS : FibQCQS := by sorry
