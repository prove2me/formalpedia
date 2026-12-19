-- Prove2me | Theorems.hex_ce.hex_9e.Thm_TrulySubquadratic3SUM_spinoti_he_exact
-- name    : TrulySubquadratic3SUM.spinoti_he_exact
-- status  : Open
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:55:28.564941+00:00
-- url     : https://prove2.me/theorems/ce9ece37-266c-50d2-89dc-6c4834e393f6
-- title:
--   Deterministic integer 3SUM at the exact Spinoti–He word-RAM exponent
-- statement:
--   For each fixed polynomial input bound, a deterministic word-RAM program decides whether three distinct input positions sum to zero in $O(n^r)$ steps, where $r=986309958007636821540212360570578176215/542229570997246866534720640876570865493$. Values at distinct positions may coincide. The exponent is the exact rational in Luka Spinoti’s refinement of Tao He’s construction. The task is to verify the source proof against the shared campaign definitions.
-- source:
--   https://github.com/LSpinoti/3sum-bound/blob/ed5aa45c3e3636a1e04d7ddba72863fae1351e86/Submission.lean — Race.bound

import Definitions.hex_ee.hex_b1.Def_TrulySubcubicAPSP_SourceSpecification

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem TrulySubquadratic3SUM.spinoti_he_exact :
    EndStatement.ThreeSum.SolvedInTime ((986309958007636821540212360570578176215 : Rat) / 542229570997246866534720640876570865493) := by sorry
