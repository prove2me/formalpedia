-- Prove2me | Theorems.hex_c0.hex_da.Thm_P06_CartesianIPSCertificateUpperBounds
-- name    : P06_CartesianIPSCertificateUpperBounds
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T10:00:26.88619+00:00
-- url     : https://prove2.me/theorems/c0dad91a-33b5-59a2-8c0b-af3037b123b9
-- title:
--   Degree-two nonlinear and degree-three slot-linear Cartesian IPS certificates
-- statement:
--   For the Cartesian disjunctive encoding of (x) and (y) and (not x or not y), with an independent copy in u,v, the two explicitly displayed source polynomials are ordinary polynomial IPS certificates over F2: both vanish when all nine source slots are zero and evaluate to 1 when the slots are specialized to their clause falsifiers. Their ordinary total degrees are at most two and three respectively. The degree-three polynomial is visibly linear in the source slots; the degree-two polynomial uses their product. No lower bound, exact optimum, or universal separation is claimed.
-- source:
--   P06 research archive, slot-linear versus nonlinear IPS; independently kernel-checked upper-bound component.

import Definitions.hex_74.hex_24.Def_P06_CartesianIPSModel

theorem P06_CartesianIPSCertificateUpperBounds :
    MvPolynomial.aeval CartesianSlots.zeroSlots CartesianSlots.nonlinearCertificate = 0 ∧
    MvPolynomial.aeval CartesianSlots.originalSlots CartesianSlots.nonlinearCertificate = 1 ∧
    CartesianSlots.nonlinearCertificate.totalDegree ≤ 2 ∧
    MvPolynomial.aeval CartesianSlots.zeroSlots CartesianSlots.linearCertificate = 0 ∧
    MvPolynomial.aeval CartesianSlots.originalSlots CartesianSlots.linearCertificate = 1 ∧
    CartesianSlots.linearCertificate.totalDegree ≤ 3 := by sorry
