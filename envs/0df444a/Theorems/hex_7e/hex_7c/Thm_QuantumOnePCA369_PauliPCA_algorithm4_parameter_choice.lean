-- Prove2me | Theorems.hex_7e.hex_7c.Thm_QuantumOnePCA369_PauliPCA_algorithm4_parameter_choice
-- name    : QuantumOnePCA369.PauliPCA.algorithm4_parameter_choice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:21:26.772537+00:00
-- url     : https://prove2.me/theorems/7e7c93e8-f01d-507a-94eb-830a2fe08258
-- title:
--   Parameters of Algorithm 4: $np/\Delta=\varepsilon$, $n\eta/(\Delta k)\le\varepsilon$, $k\ge1/\Delta\vee n$
-- statement:
--   Let $n\ge1$ be an integer and let $0<\Delta\le1$ and $0<\varepsilon\le\eta$. With the parameters of Algorithm 4,
--
--   $$k=\Big\lceil\frac{n\eta}{\Delta\varepsilon}\Big\rceil,\qquad p=\frac{\varepsilon\Delta}{n},$$
--
--   we have
--
--   1. $\dfrac{np}{\Delta}=\varepsilon$;
--   2. $\dfrac{n\eta}{\Delta k}\le\varepsilon$;
--   3. $k\ge\dfrac n\Delta$;
--   4. $k\ge\dfrac1\Delta$;
--   5. $k\ge n$.
--
--   These are the parameter facts used in the proof of Lemma 4.3: items 1–2 show that the low-mass and pruning contributions $\frac{np}{\Delta}+\frac{n\eta}{\Delta k}$ to the infidelity are at most $2\varepsilon$, and items 4–5 ($k\ge1/\Delta\vee n$) make the growth factor $e^{cn/k}$ an absolute constant. The assumption $\Delta\le1$ holds because the spectral gap of a quantum state is at most its top eigenvalue, which is at most $1$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Algorithm 4 (p. 15), lines 1–2: "Set subspace dimension $k=\lceil n\eta/(\Delta\varepsilon)\rceil$; Set mass threshold $p=\varepsilon\Delta/n$"; proof of Lemma 4.3 (p. 17): "In the second and third lines, we used $k\ge1/\Delta\vee n$" and "By our choice of $p$ and $k$, $1-|\langle\psi|\hat\psi\rangle|^2\lesssim\varepsilon+\dots$" (the terms $\frac{np}{\Delta}$ and $\frac{n\eta}{\Delta k}$).

import Mathlib

namespace QuantumOnePCA369.PauliPCA

theorem algorithm4_parameter_choice :
    ∀ (n : ℕ) (Δ η ε : ℝ), 1 ≤ n → 0 < Δ → Δ ≤ 1 → 0 < ε → ε ≤ η → (n : ℝ) * (ε * Δ / n) / Δ = ε ∧ (n : ℝ) * η / (Δ * (⌈(n : ℝ) * η / (Δ * ε)⌉₊ : ℝ)) ≤ ε ∧ (n : ℝ) / Δ ≤ (⌈(n : ℝ) * η / (Δ * ε)⌉₊ : ℝ) ∧ 1 / Δ ≤ (⌈(n : ℝ) * η / (Δ * ε)⌉₊ : ℝ) ∧ (n : ℝ) ≤ (⌈(n : ℝ) * η / (Δ * ε)⌉₊ : ℝ) := by sorry

end QuantumOnePCA369.PauliPCA
