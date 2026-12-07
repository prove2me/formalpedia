-- Prove2me | Theorems.hex_91.hex_3f.Thm_QIPCPQMA_theorem_5_4
-- name    : QIPCPQMA.theorem_5_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:44.152206+00:00
-- url     : https://prove2.me/theorems/913fc680-72e8-5f4e-91df-eea7ddfbdba5
-- title:
--   Theorem 5.4 — $\mathcal{DLH}(5,2^{-p(n)},1/q(n))$ is QMA-complete
-- statement:
--   There exist polynomials $p$ and $q$ such that the promise problem
--
--   $$\mathcal{DLH}\big(5,\ 2^{-p(n)},\ 1/q(n)\big)$$
--
--   is QMA-complete: it lies in QMA, and every promise problem in QMA reduces to it in polynomial time. Here a yes-instance is a 5-local dual-basis projector Hamiltonian $H$ on $n$ qubits with $\lambda_{\min}(H)\le 2^{-p(n)}$ and a no-instance one with $\lambda_{\min}(H)\ge 1/q(n)$.
--
--   This is the inverse-polynomial-gap starting point; Corollary 5.7 amplifies the gap to a constant.
--
--   Differences from the source:
--   - reading: n in S_yes(n), S_no(n), a(n), b(n) and k(n); instances of the promise problem → n = number of qubits of H; an instance is a binary string encoding n and the terms (basis, list of qubits, NAND circuit for f); reason: Definition 5.3 indexes by H ∈ C^{2^n}; the Section 5 preamble says terms are efficiently computable, not necessarily local
--   - reading: a, b non-decreasing (Definition 5.3) → no monotonicity requirement on a, b; reason: 2^{−p(n)} is decreasing for non-constant p, so the result's own parameters violate it; it plays no role in the yes- and no-sets
--   - encoding: m = poly(n) terms → any positive number of terms, listed in the instance string; reason: the number of terms is at most the instance length; polynomial-time reductions output polynomial-length instances
--   - encoding: λ_min(H) ≤ a(n), λ_min(H) ≥ b(n) → some unit vector has energy ⟨ψ|H|ψ⟩ ≤ a(n); every unit vector has energy ≥ b(n); reason: equivalent for Hermitian H (the minimum over the unit sphere is attained)
--   - encoding: QMA-complete → membership in the published QMAPerfectCompleteness.Main.QMA and hardness under the published polynomial-time promise reductions PromiseReduces; the proof term of a(n) < b(n) is part of the existential; reason: the standard notion; a(n) < b(n) makes the yes- and no-sets disjoint
-- source:
--   Baocheng Sun, Thomas Vidick, Probabilistically Checking Quantum Proofs, with Interaction, arXiv:2606.09588v1, p. 22, PDF 25, Theorem 5.4

import Definitions.hex_21.hex_4f.Def_QIPCPQMA_DLH

namespace QIPCPQMA

/-- arXiv:2606.09588v1, Theorem 5.4 (p. 22, PDF 25). There exist polynomials `p` and `q` such
that `DLH(5, 2^{-p(n)}, 1/q(n))` is QMA-complete (in QMA and QMA-hard under polynomial-time
reductions of promise problems). The proof term `hpq` records `2^{-p(n)} < 1/q(n)`, which makes
the yes- and no-sets disjoint. -/
theorem theorem_5_4 :
    ∃ (p q : Polynomial ℕ) (hpq : ∀ n, (1 : ℝ) / 2 ^ (p.eval n) < 1 / ((q.eval n : ℕ) : ℝ)),
      QMAComplete (DLH (fun _ => 5) (fun n => 1 / 2 ^ (p.eval n))
        (fun n => 1 / ((q.eval n : ℕ) : ℝ)) hpq) := by sorry

end QIPCPQMA
