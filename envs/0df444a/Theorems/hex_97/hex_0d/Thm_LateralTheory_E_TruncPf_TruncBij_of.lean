-- Prove2me | Theorems.hex_97.hex_0d.Thm_LateralTheory_E_TruncPf_TruncBij_of
-- name    : LateralTheory.E.TruncPf.TruncBij_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T16:03:36.691539+00:00
-- url     : https://prove2.me/theorems/970d651a-4702-5e52-b77f-e5f7e087b5ed
-- title:
--   Trunc Pf: Trunc Bij of
-- statement:
--   The Trunc Pf construction uses the Trunc Bij of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TruncBijPf.lean#L60-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TruncBijPf.lean#L60-L83

import Definitions.hex_b8.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_TruncPf
import Definitions.hex_a9.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_TruncBijPf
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
open CochainComplex.HomComplex
open LateralTheory.E.TruncBijPf

theorem LateralTheory.E.TruncPf.TruncBij_of : LateralTheory.E.TruncPf.TruncBij := by sorry
