-- Prove2me | Theorems.hex_cd.hex_41.Thm_QuantumOnePCA369_PauliPCA_lepskii_first_index_doubling
-- name    : QuantumOnePCA369.PauliPCA.lepskii_first_index_doubling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:28:01.694479+00:00
-- url     : https://prove2.me/theorems/cd41a512-e7d9-5c66-b5b8-fb2792276b66
-- title:
--   First threshold above $\beta^2$ is at most $2\beta^2$ (proof of Lemma 3.2)
-- statement:
--   Let $\beta^2_{\min}>0$ and $\beta^2\ge\beta^2_{\min}$, and set $\beta_i^2=2^i\beta^2_{\min}$. Suppose $i^*$ is the first index with $\beta^2_{i^*}\ge\beta^2$, that is,
--
--   $$\beta^2\le2^{i^*}\beta^2_{\min}\qquad\text{and}\qquad2^j\beta^2_{\min}<\beta^2\ \text{ for all }j<i^* .$$
--
--   Then
--
--   $$\beta^2_{i^*}=2^{i^*}\beta^2_{\min}\ \le\ 2\beta^2 .$$
--
--   In the proof of Lemma 3.2 this converts the accuracy $16\sqrt{\beta^2_{i^*}\log(4dI/\delta)/M}$ of Lepskii's selected estimator into a bound in terms of the true variance proxy $\beta^2$, losing only a factor $2$ inside the square root.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.2 (p. 8): "Now consider the smallest $i^*$ such that $\beta^2_{i^*}\ge\beta^2$ ... If also $\beta^2_{\min}\le\beta^2$, then $\beta^2_{i^*}=\beta^2_{\min}\le\beta^2$ if $i^*=0$ and $\beta^2_{i^*}=2\beta^2_{i^*-1}\le2\beta^2$ otherwise." Algorithm 1, line 4: $\beta_i^2=2^i\beta^2_{\min}$.

import Mathlib

namespace QuantumOnePCA369.PauliPCA

theorem lepskii_first_index_doubling :
    ∀ (bmin b2 : ℝ) (i : ℕ), 0 < bmin → bmin ≤ b2 → b2 ≤ 2 ^ i * bmin → (∀ j, j < i → 2 ^ j * bmin < b2) → 2 ^ i * bmin ≤ 2 * b2 := by sorry

end QuantumOnePCA369.PauliPCA
