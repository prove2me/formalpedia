-- Prove2me | Theorems.hex_4b.hex_66.Thm_LateralTheory_E_LeafCov2Pf_LeafCov2_of
-- name    : LateralTheory.E.LeafCov2Pf.LeafCov2_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:31:54.653204+00:00
-- url     : https://prove2.me/theorems/4b66609e-b94d-5a82-a0de-b3c71660b02d
-- title:
--   Leaf Cov2 Pf: Leaf Cov2 of
-- statement:
--   The Leaf Cov2 Pf construction uses the Leaf Cov2 of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtLocOfOpens.lean#L71-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtLocOfOpens.lean#L71-L119

import Definitions.hex_f3.hex_9d.Def_Development_EtaleCohomology_EtaleSheaves_LeafExcRingPf
import Definitions.hex_d4.hex_bb.Def_Development_EtaleCohomology_EtaleSheaves_EtLocOfOpens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LeafCov2Pf
open LateralTheory.E.t_E6Cut LateralTheory.E.LeafExcRingPf

theorem LateralTheory.E.LeafCov2Pf.LeafCov2_of : LeafCov2 := by sorry
