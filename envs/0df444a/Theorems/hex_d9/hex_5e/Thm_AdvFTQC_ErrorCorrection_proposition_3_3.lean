-- Prove2me | Theorems.hex_d9.hex_5e.Thm_AdvFTQC_ErrorCorrection_proposition_3_3
-- name    : AdvFTQC.ErrorCorrection.proposition_3_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T08:12:38.705496+00:00
-- url     : https://prove2.me/theorems/d95ec349-a7e4-5fa9-b79b-bcae55562a00
-- title:
--   Proposition 3.3 — local testability of tensor product codes: syndromes have preimages of weight $\le\mu(u,n,d)\,|s|$, $\mu=(un(n/d)^u)^\eta$
-- statement:
--   (Quoted from [Vid15].) There is an absolute constant $\eta>0$ with the following property. Let $u,n,d\in\mathbb N$ and, for $i\in[u]$, let $C_i=\ker(H_i)$ be an $[n,k_i,d_i\ge d]_q$ code with full-rank parity-check matrix $H_i\in\mathbb F_q^{(n-k_i)\times n}$, and let $H\in\mathbb F_q^{S\times N}$ be the associated product-code parity-check matrix, $N=[n]^u$. Then for every $s\in\mathrm{im}(H)$ there is $x\in\mathbb F_q^N$ with $Hx=s$ and $|x|\le\mu(u,n,d)\cdot|s|$, where $\mu(u,n,d)=(un\cdot(n/d)^u)^\eta$. Here $1\le d\le n$ (implied by $d_i\ge d$ for a nonzero code), and $\eta$ does not depend on $q,u,n,d$ or the codes.
--
--   **Formalization Note** $\mathbb F_q$ is any finite field `F`; the statement quantifies over all of them inside the existential on $\eta$. The distance of the zero code is $\infty$. "Full rank" is `rank = n - k i` together with $k_i\le n$ (an $[n,k_i]$ code). The proof is cited from [Vid15, Theorem 3.1 and Remark 4.5], as explained in Remark 3.4.
--
--   Differences from the source:
--   - encoding: d ∈ ℕ, µ(u, n, d) = (un·(n/d)^u)^η → 1 ≤ d; reason: µ divides by d and is undefined at d = 0; the nondegeneracy condition only excludes that undefined case
--   - encoding: codes [n, k_i, d_i ≥ d] → d ≤ n; reason: a nonzero code of length n has distance d_i ≤ n, so d ≤ n follows from d_i ≥ d whenever the paper's distance (Definition 3.1, min over C_i ∖ {0}) is defined; d ≤ n only excludes d > n with every C_i the zero code, whose distance the paper leaves undefined and Lean's codeDistance sets to ∞ (without the condition, u = n = 1, H_1 = (1), C_1 = {0}, d = 2 would make the Lean statement false); the nondegeneracy condition only excludes that undefined case
--   - encoding: distance d_i of C_i (min over C_i ∖ {0}) → codeDistance in ℕ∞, ∞ for the zero code; reason: the paper's minimum over the empty set is undefined; ℕ∞ is the Lean convention
--   - encoding: [n, k_i] code with full-rank H_i ∈ F^{(n−k_i)×n} → k_i ≤ n and rank H_i = n − k_i; reason: k_i ≤ n is part of being an [n, k_i] code and prevents truncated subtraction n − k_i
--   - encoding: S = ⊔_i S_i, S_i = [n]^{i−1} × [m_i] × [n]^{u−i} → Σ i, Fin (m i) × (∀ j ≠ i, Fin n); reason: the same index set, reordered
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Proposition 3.3, p. 20

import Mathlib
import Definitions.hex_9a.hex_be.Def_AdvFTQC_ErrorCorrection_Filling

open scoped BigOperators Matrix

namespace AdvFTQC.ErrorCorrection

/-- **Proposition 3.3** (local testability of tensor product codes, [Vid15]; arXiv:2608.16857v2,
p. 20). There is an absolute constant `η > 0` such that for every finite field `F_q`, all
`u, n, d ∈ ℕ` with `1 ≤ d ≤ n`, and, for `i ∈ [u]`, full-rank parity-check matrices
`H_i ∈ F_q^{(n−k_i)×n}` of `[n, k_i, d_i ≥ d]_q` codes `C_i = ker(H_i)`, every `s ∈ im(H)` of the
associated product-code parity-check matrix `H` has some `x ∈ F_q^N` with `H x = s` and
`|x| ≤ µ(u, n, d) · |s|`, where `µ(u, n, d) = (un · (n/d)^u)^η`.

`d ≤ n` is a nondegeneracy condition: a nonzero code of length `n` has distance `≤ n`, so it
follows from `d_i ≥ d` whenever the distance `d_i = min_{c ∈ C_i ∖ {0}} |c|` is defined. It only
excludes `d > n` with every `C_i` the zero code, whose distance the paper leaves undefined (a
minimum over the empty set) and `codeDistance` sets to `∞`. -/
theorem proposition_3_3 :
    ∃ η : ℝ, 0 < η ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (u n d : ℕ) (k : Fin u → ℕ)
        (H : ∀ i, Matrix (Fin (n - k i)) (Fin n) F),
        1 ≤ d → d ≤ n → (∀ i, k i ≤ n) → (∀ i, (H i).rank = n - k i) →
        (∀ i, (d : ℕ∞) ≤ AdvFTQC.Codes.codeDistance (LinearMap.ker (H i).mulVecLin)) →
        ∀ s ∈ LinearMap.range (AdvFTQC.Codes.productParityCheck H).mulVecLin,
          ∃ x : (Fin u → Fin n) → F, (AdvFTQC.Codes.productParityCheck H) *ᵥ x = s ∧
            (hammingNorm x : ℝ) ≤ fillingConst η u n d * hammingNorm s := by sorry

end AdvFTQC.ErrorCorrection
