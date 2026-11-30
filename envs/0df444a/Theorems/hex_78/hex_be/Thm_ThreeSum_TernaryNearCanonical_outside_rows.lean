-- Prove2me | Theorems.hex_78.hex_be.Thm_ThreeSum_TernaryNearCanonical_outside_rows
-- name    : ThreeSum.TernaryNearCanonical.outside_rows
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T12:11:33.896645+00:00
-- url     : https://prove2.me/theorems/78be886f-8b3d-48ec-a71e-4806f98931dd
-- title:
--   Ternary Near Canonical: outside rows
-- statement:
--   With the exact cutoff, every emitted row lies outside the stored bank.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryNearCanonical.lean#L80-L84
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryNearCanonical.lean#L80-L84

import Definitions.hex_c8.hex_c6.Def_Submission_ThreeSum_TernaryNearBankEnumeration
import Definitions.hex_d6.hex_a0.Def_Submission_ThreeSum_TernaryCodeSemantics
import Definitions.hex_59.hex_ae.Def_Submission_ThreeSum_LightTernaryNearPair
import Definitions.hex_d1.hex_40.Def_Submission_ThreeSum_TernaryNearCanonical
set_option autoImplicit false
open ThreeSum ThreeSum.TernaryNearCanonical
open ThreeSum.TernaryJointType ThreeSum.TernaryBank ThreeSum.TernaryBankEnumeration
open ThreeSum.TernaryCodeSemantics
set_option maxHeartbeats 2000000

theorem ThreeSum.TernaryNearCanonical.outside_rows {N j T : ℕ} (Q : TritWord N) (hQ : T<rank Q)
    (hj : j<(TernaryNearEnumeration.codes (wordList Q) (rank Q-(T+1))).length) :
    Below (word Q (rank Q-(T+1)) j) Q ∧ T<rank (word Q (rank Q-(T+1)) j) := by sorry
