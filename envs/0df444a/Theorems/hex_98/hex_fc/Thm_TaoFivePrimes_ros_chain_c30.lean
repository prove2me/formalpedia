-- Prove2me | Theorems.hex_98.hex_fc.Thm_TaoFivePrimes_ros_chain_c30
-- name    : TaoFivePrimes.ros_chain_c30
-- status  : Proved
-- author  : @andreaskapfer
-- created : 2026-10-04T11:14:08.896993+00:00
-- url     : https://prove2.me/theorems/98fca656-e76c-420c-8218-0323fa56a497
-- title:
--   Rosser-Schoenfeld product bound certificate: (75502135, 77889202]
-- statement:
--   Segment c30 of the chained kernel certificate for the Rosser-Schoenfeld Mertens product lower bound, spanning the interval (75502135, 77889202]. Conditionally on e^gamma < 577216170667183/10^15 and on the incoming state 10^15 * logProd(75502135) >= 3475324939988510, it exports the outgoing state 10^15 * logProd(77889202) >= 3477037521010666 and proves that exp(gamma) * log x < prod_{p <= x} p/(p-1) for every real x with 75502135 < x <= 77889202. The interval is partitioned into consecutive prime-interval blocks grouped into chained groups; each block inequality is discharged by kernel computation and the groups are chained. The segment is independent of the others: the incoming state is a hypothesis.
-- source:
--   Rosser & Schoenfeld, Approximate formulas for some functions of prime numbers, Illinois J. Math. 6 (1962), 64-94; companion to the platform theorem TaoFivePrimes.rosser_schoenfeld_product_bound_lower; kernel-verified block certificate.

import Definitions.hex_9e.hex_b4.Def_ros_lower

theorem TaoFivePrimes.ros_chain_c30 (hγ : Real.eulerMascheroniConstant < (RosserLower.gammaUpS : ℝ) / (RosserLower.S : ℝ))
    (hstate : (3475324939988510 : ℝ) ≤ (RosserLower.S : ℝ) * RosserLower.logProd 75502135) :
    (3477037521010666 : ℝ) ≤ (RosserLower.S : ℝ) * RosserLower.logProd 77889202 ∧
      (∀ x : ℝ, (75502135 : ℝ) < x → x ≤ (77889202 : ℝ) →
        Real.exp Real.eulerMascheroniConstant * Real.log x < RosserProductCertificate.eulerProduct ⌊x⌋₊) := by sorry
