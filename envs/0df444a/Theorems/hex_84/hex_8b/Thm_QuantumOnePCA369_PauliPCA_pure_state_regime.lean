-- Prove2me | Theorems.hex_84.hex_8b.Thm_QuantumOnePCA369_PauliPCA_pure_state_regime
-- name    : QuantumOnePCA369.PauliPCA.pure_state_regime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:03:36.81634+00:00
-- url     : https://prove2.me/theorems/848bdcb5-04dd-5a51-af72-f4726f6c50b1
-- title:
--   Pure states: $\Delta=1$, $\eta=\varepsilon$, copies $2^n\eta^2/(\Delta^3\varepsilon^3)=2^n/\varepsilon$
-- statement:
--   Let $\rho$ be an $n$-qubit density matrix ($n\ge1$) with eigenvalues $\lambda_1\ge\lambda_2\ge\cdots$, and let $\varepsilon>0$ and $a\in\mathbb R$. Use the parameters of Theorem 1.1: $\Delta=\lambda_1-\lambda_2$ and $\eta=\max(1-\lambda_1,\varepsilon)$. If $\rho$ is pure, i.e. $\lambda_1=1$, then:
--
--   1. $\lambda_2=0$, so $\Delta=1$;
--   2. $\eta=\varepsilon$, so $\eta/\varepsilon=1$;
--   3. the copy-complexity factor of Theorem 1.1 collapses:
--
--   $$\frac{2^n\eta^2}{\Delta^3\varepsilon^3}=\frac{2^n}{\varepsilon};$$
--
--   4. the runtime factor satisfies $\big(\eta/(\Delta\varepsilon)\big)^a=1$, so the runtime is $\tilde O(2^n/\varepsilon)$.
--
--   This makes precise the remark after Theorem 1.1 that, for pure states, the algorithm achieves the $\tilde O(2^n/\varepsilon)$ copy and time complexity of pure-state tomography [GGH+26]. These are exactly the quantities in the formal statement `quantum_one_pca`.
--
--   **Formalization Note** $\lambda_i$ is `sortedEig` at index $i-1$ (eigenvalues in decreasing order). The proof uses that the eigenvalues of a density matrix are nonnegative and sum to $1$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), discussion after Theorem 1.1 (p. 2): "A key quantity which emerges from our theorem is the ratio $\eta/\varepsilon$ ... In particular, in the special case where $\lambda=1$, i.e. when the state $\rho$ is pure, we have that $\eta/\varepsilon=\Theta(1)$. Therefore, our result recovers both the copy and runtime complexity of [GGH+26] for pure state tomography", with Theorem 1.1 (p. 1–2): copies $O\big(\frac{2^n}{\Delta^3\varepsilon^3}\eta^2\cdots\big)$ and time $\tilde O\big(\frac{2^n}{\varepsilon}\mathrm{poly}(\frac1\Delta,\frac\eta\varepsilon)\log(1/\delta)\big)$, where $\Delta=\lambda-\lambda_2$ and $\eta$ bounds $1-\lambda$.

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open scoped ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem pure_state_regime :
    ∀ (n : ℕ) (ρ : Matrix (Bits n) (Bits n) ℂ) (hρ : IsDensity ρ) (ε a : ℝ), 1 ≤ n → 0 < ε → sortedEig hρ.1.isHermitian 0 = 1 → sortedEig hρ.1.isHermitian 1 = 0 ∧ sortedEig hρ.1.isHermitian 0 - sortedEig hρ.1.isHermitian 1 = 1 ∧ max (1 - sortedEig hρ.1.isHermitian 0) ε = ε ∧ (2 : ℝ) ^ n * (max (1 - sortedEig hρ.1.isHermitian 0) ε) ^ 2 / ((sortedEig hρ.1.isHermitian 0 - sortedEig hρ.1.isHermitian 1) ^ 3 * ε ^ 3) = 2 ^ n / ε ∧ (max (1 - sortedEig hρ.1.isHermitian 0) ε / ((sortedEig hρ.1.isHermitian 0 - sortedEig hρ.1.isHermitian 1) * ε)) ^ a = 1 := by sorry

end QuantumOnePCA369.PauliPCA
