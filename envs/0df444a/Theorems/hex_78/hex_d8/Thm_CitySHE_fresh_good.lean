-- Prove2me | Theorems.hex_78.hex_d8.Thm_CitySHE_fresh_good
-- name    : CitySHE.fresh_good
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T23:26:05.633542+00:00
-- url     : https://prove2.me/theorems/78d86d23-adc2-5a31-864f-ca157e926b0f
-- title:
--   Expanded fresh ciphertexts are good (Claim B.2)
-- statement:
--   Let $S$ be a sampler whose sparse rows and the rows of whose sparse matrices have at most $k$ nonzero entries, and whose noise is nonzero with probability at most $\nu$. Fix $s,t\in F^n$ and $\mu\in F$. Over independent coins for $C_{\mathrm{ek},i}=S.\mathsf{gsw}(s,\mathrm{ext}(t)_i)$, $i<\ell$, and for the Regev encryption $S.\mathsf{reg}(t,\mu)$, the matrix
--   $$\mathsf{expand}\bigl(C_{\mathrm{ek}},\ S.\mathsf{reg}(t,\mu)\bigr)$$
--   is $\bigl((k+1)^2,\ (k+2)\nu\bigr)$-good for $\mu$ under $s$.
-- source:
--   H. Corrigan-Gibbs, A. Henzinger, Y. T. Kalai, V. Vaikuntanathan, Somewhat Homomorphic Encryption from Linear Homomorphism and Sparse LPN, EUROCRYPT 2025, https://eprint.iacr.org/2024/1760 (Construction 3.2, Theorem 3.1, Lemma 2.4, Appendix B Claims B.1-B.5)

import Definitions.hex_19.hex_27.Def_CitySHE

namespace CitySHE

/-- **Expanded fresh ciphertexts are good** (Claim B.2). If sparse rows and the rows of sparse
matrices have at most `k` nonzero entries and the noise is nonzero with probability at most
`ν`, then for fixed keys `s, t` and message `μ`, over the coins of the GSW encryptions
`C_ek,i = GSWEnc(s, ext t i)` and of `Enc_t(μ)`, the matrix `Expand(C_ek, Enc_t(μ))` is
`((k+1)², (k+2)ν)`-good for `μ`. -/
theorem fresh_good {q n : ℕ} [NeZero q] (S : Samp q n) (k : ℕ) (ν : ℝ)
    (hrow : ∀ r, wt (S.row r) ≤ k) (hmat : ∀ d i, wt (S.mat d i) ≤ k)
    (hν : prob (fun c : S.NC => S.noise c ≠ 0) ≤ ν) (s t : Fin n → ZMod q) (μ : ZMod q) :
    Good (fun w : (Fin (n + 1) → S.GC) × (S.RS × S.NC) =>
        expand (fun i => S.gsw s (ext t i) (w.1 i)) (S.reg t μ w.2))
      s μ ((k + 1) ^ 2) ((k + 2) * ν) := by
  sorry

end CitySHE
