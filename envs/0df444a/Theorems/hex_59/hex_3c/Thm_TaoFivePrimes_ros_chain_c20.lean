-- Prove2me | Theorems.hex_59.hex_3c.Thm_TaoFivePrimes_ros_chain_c20
-- name    : TaoFivePrimes.ros_chain_c20
-- status  : Proved
-- author  : @andreaskapfer
-- created : 2026-10-04T11:13:17.633441+00:00
-- url     : https://prove2.me/theorems/593c2749-66f6-460b-ac7d-3ce51e085bf5
-- title:
--   Rosser-Schoenfeld product bound certificate: (50789637, 53155500]
-- statement:
--   Segment c20 of the chained kernel certificate for the Rosser-Schoenfeld Mertens product lower bound, spanning the interval (50789637, 53155500]. Conditionally on e^gamma < 577216170667183/10^15 and on the incoming state 10^15 * logProd(50789637) >= 3453227328165421, it exports the outgoing state 10^15 * logProd(53155500) >= 3455789502770589 and proves that exp(gamma) * log x < prod_{p <= x} p/(p-1) for every real x with 50789637 < x <= 53155500. The interval is partitioned into consecutive prime-interval blocks grouped into chained groups; each block inequality is discharged by kernel computation and the groups are chained. The segment is independent of the others: the incoming state is a hypothesis.
-- source:
--   Rosser & Schoenfeld, Approximate formulas for some functions of prime numbers, Illinois J. Math. 6 (1962), 64-94; companion to the platform theorem TaoFivePrimes.rosser_schoenfeld_product_bound_lower; kernel-verified block certificate.

import Definitions.hex_9e.hex_b4.Def_ros_lower

theorem TaoFivePrimes.ros_chain_c20 (hγ : Real.eulerMascheroniConstant < (RosserLower.gammaUpS : ℝ) / (RosserLower.S : ℝ))
    (hstate : (3453227328165421 : ℝ) ≤ (RosserLower.S : ℝ) * RosserLower.logProd 50789637) :
    (3455789502770589 : ℝ) ≤ (RosserLower.S : ℝ) * RosserLower.logProd 53155500 ∧
      (∀ x : ℝ, (50789637 : ℝ) < x → x ≤ (53155500 : ℝ) →
        Real.exp Real.eulerMascheroniConstant * Real.log x < RosserProductCertificate.eulerProduct ⌊x⌋₊) := by sorry
