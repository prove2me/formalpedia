-- Prove2me | Theorems.hex_65.hex_cd.Thm_P06JointChainDegree
-- name    : P06JointChainDegree
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-15T01:14:41.888482+00:00
-- url     : https://prove2.me/theorems/65cd9269-a116-54f6-989c-b0774469ab0e
-- title:
--   Exact degree separation for source-linear and general IPS certificates of converging transitive chains
-- statement:
--   Let $h\geq1$ disjoint, nonempty, fully transitive directed chains of lengths $a_1,\ldots,a_h$ feed a common sink. Include the sink unit clause and Boolean axioms, and measure the total degree jointly in input variables and source placeholders before substitution. The minimum degree of an arbitrary IPS certificate is exactly $h+1$. If certificates are restricted to be linear in the source placeholders, the minimum degree is exactly $2+\sum_i a_i-\max_i a_i$. In particular, two equal chains of length $m$ have respective minima $3$ and $m+2$. The statement concerns this specific high-indegree encoding, not arbitrary CNF formulas.
-- source:
--   P06 transitive-chain auxiliary research record, 2026-12-10; independently formalized.

import Definitions.hex_45.hex_61.Def_P06ChainJoined
open ChainSyntacticDegree TransitiveChainLower BooleanCubeDegree

theorem P06JointChainDegree {h : ℕ} (len : Fin h → ℕ)
    (hn : ∀ i, 0 < len i) (m : Fin h) (hmax : ∀ i, len i ≤ len m) :
    (∃ H : ChainSyntacticDegree.P (Var len ⊕ Slot len),
      MvPolynomial.aeval (originalZeroImage (σ := Slot len)) H = 0 ∧
      MvPolynomial.aeval (originalFullImage (sources len)) H = 1 ∧
      H.totalDegree ≤ h + 1) ∧
    (∀ H : ChainSyntacticDegree.P (Var len ⊕ Slot len),
      MvPolynomial.aeval (originalZeroImage (σ := Slot len)) H = 0 →
      MvPolynomial.aeval (originalFullImage (sources len)) H = 1 →
      h + 1 ≤ H.totalDegree) ∧
    (∃ c : Slot len → ChainSyntacticDegree.P (Var len),
      MvPolynomial.aeval (originalFullImage (sources len)) (linearCertificate c) = 1 ∧
      (linearCertificate c).totalDegree ≤ remainingLength len m + 2) ∧
    (∀ c : Slot len → ChainSyntacticDegree.P (Var len),
      MvPolynomial.aeval (originalFullImage (sources len)) (linearCertificate c) = 1 →
      remainingLength len m + 2 ≤ (linearCertificate c).totalDegree) := by sorry
