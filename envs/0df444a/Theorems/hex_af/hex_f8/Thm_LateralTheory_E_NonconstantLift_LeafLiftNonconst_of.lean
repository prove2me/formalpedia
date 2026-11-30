-- Prove2me | Theorems.hex_af.hex_f8.Thm_LateralTheory_E_NonconstantLift_LeafLiftNonconst_of
-- name    : LateralTheory.E.NonconstantLift.LeafLiftNonconst_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:05:04.361853+00:00
-- url     : https://prove2.me/theorems/aff8ccb6-6c83-5eea-ab10-99899cb3c419
-- title:
--   Nonconstant Lift: Leaf Lift Nonconst of
-- statement:
--   The Nonconstant Lift construction uses the Leaf Lift Nonconst of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafLiftNonconstOf.lean#L106-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafLiftNonconstOf.lean#L106-L122

import Definitions.hex_f7.hex_d3.Def_Development_EtaleCohomology_EtaleSheaves_QuotientFieldNonconstantLift
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_16.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_LeafLiftNonconstOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.NonconstantLift

theorem LateralTheory.E.NonconstantLift.LeafLiftNonconst_of : LateralTheory.E.QuotientFieldNonconstantLift.LeafLiftNonconst := by sorry
