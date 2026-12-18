-- Prove2me | Theorems.hex_aa.hex_9b.Thm_RandQLDPCGV_proposition_3_2
-- name    : RandQLDPCGV.proposition_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:07.624971+00:00
-- url     : https://prove2.me/theorems/aa9b2498-e65a-58a3-876e-4c885d976ac2
-- title:
--   Proposition 3.2 — Random Model 1: probability that $z$ is a nontrivial logical
-- statement:
--   Let $L_{\rm out}\le\mathbb F_p^{2mn}$ be an isotropic subspace and draw $\varphi_1,\dots,\varphi_n$ independently and uniformly from the symplectic automorphisms of $\mathbb F_p^{2m}$ (Random Model 1, $L_{\rm con}=\Phi(L_{\rm out})$). For a fixed $z=(z_1,\dots,z_n)\in\mathbb F_p^{2mn}$ with block support $S=\{i:z_i\ne0\}$,
--   $$\Pr_\Phi\big[z\in L_{\rm con}^{\perp_{\rm sym}}\setminus L_{\rm con}\big]=(p^{2m}-1)^{-|S|}\cdot A_S\big(L_{\rm out}^{\perp_{\rm sym}}\setminus L_{\rm out}\big).$$
--
--   The probability of a fixed error being an undetectable logical thus depends only on the outer code's support distribution.
--
--   Differences from the source:
--   - generalization: L_out an [[n, k, d_out]]_q stabilizer code (dim L_out = m(n − k)) → any isotropic L_out ⩽ F_p^{2mn}; reason: the dimension of L_out is not used; every [[n, k]]_q code is isotropic, so the statement specializes to the printed one
--   - encoding: Pr over the random model → uniform probability |{x ∈ S : E(x)}|/|S| over the finite sample space S of the model; reason: all the paper's random choices are uniform over finite sets
--   - encoding: A_S(M) written as the set {y ∈ M : Supp(y) = S} → its cardinality; the power (p^{2m} − 1)^{−|S|} as an integer power in ℝ; reason: the identity is between numbers
-- source:
--   Mittal, Srivastava, Tulsiani, Wootters, Random Quantum LDPC Codes Approaching the Gilbert–Varshamov Bound, arXiv:2610.02648v1, Proposition 3.2, p. 10 (PDF 12)

import Mathlib
import Definitions.hex_80.hex_5d.Def_RandQLDPCGV_Concat

namespace RandQLDPCGV

/-- Proposition 3.2 (arXiv:2610.02648v1, p. 10): under Random Model 1, for a fixed
`z ∈ F_p^{2mn}` with block support `S`,
`Pr_Φ[z ∈ L_con^{⊥sym} \ L_con] = (p^{2m} − 1)^{−|S|} · A_S(L_out^{⊥sym} \ L_out)`. -/
theorem proposition_3_2 {p : ℕ} [Fact p.Prime] {n m : ℕ}
    (Lout : Submodule (ZMod p) (QV p (Fin n × Fin m))) (hLout : IsIsotropic Lout)
    (z : QV p (Fin n × Fin m)) :
    unifProb (model1Space p (Fin n) (Fin m)) (fun Φ => z ∈ logicals (model1Code Lout Φ)) =
      ((p : ℝ) ^ (2 * m) - 1) ^ (-((blockSupp z).card : ℤ)) *
        (countSupp (logicals Lout) (blockSupp z) : ℝ) := by sorry

end RandQLDPCGV
