-- Prove2me | Theorems.hex_c0.hex_2a.Thm_QuantumOnePCA369_PauliPCA_residual_telescope_le
-- name    : QuantumOnePCA369.PauliPCA.residual_telescope_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:15:26.212134+00:00
-- url     : https://prove2.me/theorems/c02a2fc6-a0c4-4699-8a36-09495591d776
-- title:
--   Inductive residual bound with $(1+c/k)$ amplification and low-mass blocks (proof of Lemma 4.3)
-- statement:
--   Let $r_\ell,e_\ell,f_\ell:\{0,1\}^\ell\to[0,\infty)$ be nonnegative functions on bit strings of each length, let $q\ge0$, and let $1\le a\le L$. Suppose that for every layer $1\le\ell<L$ and every prefix $s\in\{0,1\}^\ell$, one of the following holds:
--
--   1. (low-mass block) $r_\ell(s)\le f_\ell(s)$;
--   2. (high-mass block) $r_\ell(s)\le(1+q)\big(r_{\ell+1}(s0)+r_{\ell+1}(s1)\big)+e_\ell(s)$.
--
--   Suppose also that $r_L\equiv0$. Then
--   $$\sum_{s\in\{0,1\}^a}r_a(s)\ \le\ \sum_{\ell=a}^{L-1}(1+q)^{\ell-a}\sum_{s\in\{0,1\}^\ell}\big(f_\ell(s)+e_\ell(s)\big).$$
--
--   This is the inductive step "By induction and (6)" on p. 17 of the proof of Lemma 4.3, with $q=c/k$:
--
--   - $r_s$ is the pruning residual.
--   - Blocks with $\operatorname{tr}(|s\rangle\langle s|\otimes I\rho)<p/2^\ell$ are bounded trivially by $f_s=\operatorname{tr}(|s\rangle\langle s|\otimes I\rho)/\lambda$.
--   - The other blocks satisfy the recursion obtained from (5) and (7), with $e_s$ the noise and trace terms.
--
--   Bounding $(1+q)^{\ell-a}\le(1+q)^{L-1-a}$ recovers the paper's displayed estimate.
--
--   **Formalization Note** $s0,s1$ are `childBits (ℓ+1) s 0` and `childBits (ℓ+1) s 1`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.3 (p. 17): "By induction and (6), $\|(I-\tilde\Pi_\emptyset)|\psi\rangle\|_2^2\le(1+\frac ck)^{\ell_0-1}\sum_{\ell=1}^{\ell_0}\sum_{s:\,\mathrm{tr}<p/2^\ell}r_s+c(1+\frac ck)^{\ell_0-2}\sum_{\ell=1}^{\ell_0-1}\sum_{s:\,\mathrm{tr}\ge p/2^\ell}(\dots)$"

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

namespace QuantumOnePCA369.PauliPCA

theorem residual_telescope_le :
    ∀ (r e f : (ℓ : ℕ) → Bits ℓ → ℝ) (q : ℝ) (a L : ℕ), 1 ≤ a → a ≤ L → 0 ≤ q →
      (∀ ℓ s, 0 ≤ r ℓ s) → (∀ ℓ s, 0 ≤ e ℓ s) → (∀ ℓ s, 0 ≤ f ℓ s) →
      (∀ ℓ, 1 ≤ ℓ → ℓ < L → ∀ s : Bits ℓ, r ℓ s ≤ f ℓ s ∨
        r ℓ s ≤ (1 + q) * (r (ℓ + 1) (childBits (ℓ + 1) s 0) + r (ℓ + 1) (childBits (ℓ + 1) s 1))
          + e ℓ s) →
      (∀ s : Bits L, r L s = 0) →
      ∑ s : Bits a, r a s ≤
        ∑ ℓ ∈ Finset.Ico a L, (1 + q) ^ (ℓ - a) * ∑ s : Bits ℓ, (f ℓ s + e ℓ s) := by sorry

end QuantumOnePCA369.PauliPCA
