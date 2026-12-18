-- Prove2me | Theorems.hex_69.hex_92.Thm_RandQLDPCGV_lemma_4_1
-- name    : RandQLDPCGV.lemma_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:42.342841+00:00
-- url     : https://prove2.me/theorems/69924bb8-d0f1-52e4-a3a2-3206a1dd2822
-- title:
--   Lemma 4.1 — uniformity of a single coordinate
-- statement:
--   Let $m\le n_{\rm inn}$. Let $L\le\mathbb F_p^{2n_{\rm inn}}$ be a uniformly random isotropic subspace of dimension $n_{\rm inn}-m$ and $\varphi$ a uniformly random symplectic isomorphism $\mathbb F_p^{2m}\to L^{\perp_{\rm sym}}/L$. For every fixed nonzero $y\in\mathbb F_p^{2m}$ and nonzero $z\in\mathbb F_p^{2n_{\rm inn}}$,
--   $$\Pr_{\varphi,L}\big[z\in L+\varphi(y)\big]=\frac{p^{n_{\rm inn}-m}}{p^{2n_{\rm inn}}-1}=\frac{p^{-(n_{\rm inn}+m)}}{1-p^{-2n_{\rm inn}}}.$$
--
--   This is the single-block input of all distance estimates for Random Model 2.
--
--   **Formalization Note** $(L,\varphi)$ is drawn uniformly among inner encodings ($\varphi$ a symplectic lift into $L^{\perp_{\rm sym}}$ with image meeting $L$ in $0$); this induces the uniform symplectic isomorphism onto $L^{\perp_{\rm sym}}/L$, and the event depends only on the coset $\varphi(y)+L$.
--
--   Differences from the source:
--   - encoding: φ uniform among symplectic isomorphisms F_p^{2m} → L^⊥/L → (L, φ) uniform among inner encodings (lifts into L^⊥ with image meeting L in 0); reason: each quotient isomorphism has |L|^{2m} lifts, so the induced law is the paper's; the event depends only on φ(y) + L
--   - reading: dimension n_inn − m → hypothesis m ≤ n_inn; reason: a dimension is nonnegative
--   - encoding: Pr over the random model → uniform probability |{x ∈ S : E(x)}|/|S| over the finite sample space S of the model; reason: all the paper's random choices are uniform over finite sets
-- source:
--   Mittal, Srivastava, Tulsiani, Wootters, Random Quantum LDPC Codes Approaching the Gilbert–Varshamov Bound, arXiv:2610.02648v1, Lemma 4.1, p. 16 (PDF 18)

import Mathlib
import Definitions.hex_80.hex_5d.Def_RandQLDPCGV_Concat

namespace RandQLDPCGV

/-- Lemma 4.1 (arXiv:2610.02648v1, p. 16): for `L ⩽ F_p^{2n_inn}` uniformly random isotropic of
dimension `n_inn − m` and `φ` a uniformly random symplectic isomorphism `F_p^{2m} → L^{⊥sym}/L`
(here: a uniformly random inner encoding `(L, φ)`), for all fixed nonzero `y ∈ F_p^{2m}` and
`z ∈ F_p^{2n_inn}`,
`Pr[z ∈ L + φ(y)] = p^{n_inn − m}/(p^{2n_inn} − 1) = p^{−(n_inn+m)}/(1 − p^{−2n_inn})`. -/
theorem lemma_4_1 {p : ℕ} [Fact p.Prime] {m ninn : ℕ} (hm : m ≤ ninn)
    (y : QV p (Fin m)) (hy : y ≠ 0) (z : QV p (Fin ninn)) (hz : z ≠ 0) :
    unifProb (innerEncodings p (Fin m) (Fin ninn)) (fun x => z - x.2 y ∈ x.1) =
        (p : ℝ) ^ (ninn - m) / ((p : ℝ) ^ (2 * ninn) - 1) ∧
      (p : ℝ) ^ (ninn - m) / ((p : ℝ) ^ (2 * ninn) - 1) =
        (p : ℝ) ^ (-((ninn + m : ℕ) : ℤ)) / (1 - (p : ℝ) ^ (-((2 * ninn : ℕ) : ℤ))) := by sorry

end RandQLDPCGV
