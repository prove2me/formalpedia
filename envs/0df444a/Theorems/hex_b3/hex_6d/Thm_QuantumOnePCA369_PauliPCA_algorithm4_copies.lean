-- Prove2me | Theorems.hex_b3.hex_6d.Thm_QuantumOnePCA369_PauliPCA_algorithm4_copies
-- name    : QuantumOnePCA369.PauliPCA.algorithm4_copies
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:16:49.16506+00:00
-- url     : https://prove2.me/theorems/b36d8523-6697-53e6-8588-183a22315c47
-- title:
--   Copy count of Algorithm 4
-- statement:
--   For every value of the algorithm constant $C_M$ there are constants $C$ and $a$ such that the following holds. Let $n\ge1$, $0<\Delta\le 1$, $\eta>0$, $0<\varepsilon\le\eta$ and $\delta>0$. Then the number $N$ of copies of the state measured by Algorithm 4 (with block size $M=\lceil C_M\,\tfrac{n^5\eta^2}{\Delta^3\varepsilon^3}\log\tfrac{n^3\eta}{\Delta^2\varepsilon^2\delta}\rceil$) satisfies
--
--   $$N \le \Big\lceil C\cdot \frac{2^n\,\eta^2}{\Delta^3\varepsilon^3}\; L^{a}\; D\Big\rceil,\qquad L=n+\log(2+1/\varepsilon)+\log(2+1/\Delta)+\log(2+\eta),\quad D=\log(2+1/\delta).$$
--
--   This is the sample-complexity part of Lemma 4.3: each of the at most $n$ layers running Algorithm 3 measures $2^n R$ copies with $R=2M\lceil\log_2(\beta_{\max}^2/\beta_{\min}^2)\rceil$ rounds, and $\log_2(\beta_{\max}^2/\beta_{\min}^2)=O(L)$.
--
--   **Formalization Note** The condition $\Delta\le1$ always holds for a spectral gap of a density matrix; it is stated explicitly so that the bound is a purely arithmetic statement about the protocol.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Section 4.2, Algorithm 4 (p. 15) and Lemma 4.3 (pp. 15–17); the copy bound $N=\tilde O(2^n\eta^2\log(1/\delta)/(\Delta^3\varepsilon^3))$ in Lemma 4.3, with the per-layer copy counts of lines 10 and 14 of Algorithm 4

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Definitions.hex_f2.hex_a7.Def_QuantumOnePCA369_PauliPCA_Protocol
import Definitions.hex_9f.hex_73.Def_QuantumOnePCA369_PauliPCA_SubspacePruning

namespace QuantumOnePCA369.PauliPCA

theorem algorithm4_copies : ∀ CM : ℝ, ∃ C a : ℝ, ∀ (ch : SpectralChooser) (n : ℕ) (Δ η ε δ : ℝ),
    1 ≤ n → 0 < Δ → Δ ≤ 1 → 0 < η → 0 < ε → ε ≤ η → 0 < δ →
    (alg4 ch CM n Δ η ε δ).copies ≤
      ⌈C * 2 ^ n * η ^ 2 / (Δ ^ 3 * ε ^ 3) * polylogL n Δ η ε ^ a * confD δ⌉₊ := by sorry

end QuantumOnePCA369.PauliPCA
