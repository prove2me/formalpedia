-- Prove2me | Theorems.hex_d9.hex_83.Thm_LateralTheory_E_IntFibPf_IntFib_of
-- name    : LateralTheory.E.IntFibPf.IntFib_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:54:06.291274+00:00
-- url     : https://prove2.me/theorems/d9839185-d4ba-5bc6-b615-07b1f9a231b1
-- title:
--   Int Fib Pf: Int Fib of
-- statement:
--   The Int Fib Pf construction uses the Int Fib of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntFibPf.lean#L50-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntFibPf.lean#L50-L66

import Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_IntPBPf
import Definitions.hex_50.hex_4b.Def_Development_EtaleCohomology_EtaleSheaves_IntFibPf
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
open LateralTheory LateralTheory.E LateralTheory.E.IntFibPf

theorem LateralTheory.E.IntFibPf.IntFib_of : LateralTheory.E.IntPBPf.IntFib := by sorry
