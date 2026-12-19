-- Prove2me | Theorems.hex_85.hex_22.Thm_P08_ThreeDeleteGapArithmetic
-- name    : P08_ThreeDeleteGapArithmetic
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T20:57:08.023228+00:00
-- url     : https://prove2.me/theorems/85221732-bae0-5fc4-a383-8c705e56fd29
-- title:
--   Three-deletion gap constraints force a forbidden distance interval
-- statement:
--   For natural r,h,b,c satisfying h,b ≤ r−1, b+c ≤ r, 2r−1 ≤ h+b+c, b+r ≤ r or 2r−1 ≤ b+r, and b>0, necessarily h=b=r−1, c=1 and h+b=2r−2. If in addition r≥4 and dist+h+b+(r+2)=4r+1, then r<dist<2r−1. Natural subtraction is truncated. This proves only the stated arithmetic consequences, not the complete circular geometry or all deletion orderings.
-- source:
--   GitLab research/p13-prove2me-parallel-b, commit 0b89efea4eb1552aa0600049f79c6abf1976e4a9, .github/research/formalization/P13/B/workbench/P08-three-delete-source-gap-213800/Proof.lean; fixed original event 2512323e697a949849c847245688102472bf139f.

import Definitions.hex_97.hex_ae.Def_P08_ThreeDeleteGapModel

theorem P08_ThreeDeleteGapArithmetic : P08Triple.Statement := by sorry
