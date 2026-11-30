-- Prove2me | Theorems.hex_54.hex_b1.Thm_LateralTheory_E_E4_lgi_mono
-- name    : LateralTheory.E.E4.lgi_mono
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:19:29.521166+00:00
-- url     : https://prove2.me/theorems/54b1839b-b372-5f24-aefc-c90813657057
-- title:
--   E4: lgi mono
-- statement:
--   The E4 construction uses the lgi mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafOrdInfHomPf.lean#L117-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafOrdInfHomPf.lean#L117-L122

import Mathlib
import Definitions.hex_cf.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafOrdInfHomPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.E4
open Polynomial
open Polynomial

theorem LateralTheory.E.E4.lgi_mono {k L : Type} [Field k] [Field L] [Algebra k L] {S T : Subalgebra k L} (hST : S ≤ T) (x : L)
    (hx : IsIntegral S x) : IsIntegral T x := by sorry
