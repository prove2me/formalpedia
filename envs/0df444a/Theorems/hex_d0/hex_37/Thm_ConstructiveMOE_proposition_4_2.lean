-- Prove2me | Theorems.hex_d0.hex_37.Thm_ConstructiveMOE_proposition_4_2
-- name    : ConstructiveMOE.proposition_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:31.138082+00:00
-- url     : https://prove2.me/theorems/d0370572-83ef-5863-8b09-68214d48a9d4
-- title:
--   Proposition 4.2 — large $H_{\min}(\Phi)$: $H(\Phi(\rho))\ge\log k-L^2/(k(1-\varepsilon)^2)$ when $\mathcal N_\eta$ is an $\varepsilon$-net, $\varepsilon<1$
-- statement:
--   Section 3 parameters: $k=2^s$ ($s\ge1$), an integer $m\ge1$, an integer $\eta>\sqrt{k(k-1)}$, $L>3$. Suppose the net $\mathcal N_\eta$ in (3.10) is an $\varepsilon$-net of $S_F$ with $\varepsilon<1$. For any input density matrix $\rho$,
--   $$H(\Phi(\rho))\ge\log k-\frac{L^2}{k(1-\varepsilon)^2}.$$
--
--   Differences from the source:
--   - encoding: generators $a_j=P^jQP^{-j}$ indexed by $j=1,\dots,k$ → indexed by `i : Fin k` with $j=i+1$; reason: Lean convention; same matrices, relabelled index
--   - reading: $R=\sum_{q\in\{-\eta,\dots,\eta\}^r\setminus\{0\}}(T_{A_q}/L)^{2m}$ (3.13) → the sum runs over the integer coordinate vectors $q$ (two $q$ with the same net point $A_q$ each contribute), as printed; reason: follows the display (3.13) literally; the trace bound (3.14) counts $(2\eta+1)^r$ terms, which matches a sum over $q$
-- source:
--   L. Shou, A. V. Gorshkov, A constructive violation of additivity of minimum output von Neumann entropy, arXiv:2609.23946v2, Proposition 4.2, p. 9

import Mathlib
import Definitions.hex_3c.hex_d9.Def_ConstructiveMOE_Damping

open Matrix

namespace ConstructiveMOE

/-- **Proposition 4.2** (large `H_min(Φ)`), Shou–Gorshkov, arXiv:2609.23946v2, p. 9. Section 3
parameters: `k = 2^s` (`s ≥ 1`), an integer `m ≥ 1`, an integer `η > √(k(k − 1))`, `L > 3`. Suppose
the net `N_η` of (3.10) is an `ε`-net of `S_F` with `ε < 1`. Then for any input density matrix `ρ`,
`H(Φ(ρ)) ≥ log k − L²/(k(1 − ε)²)` (4.4). -/
theorem proposition_4_2 (k m η : ℕ) [NeZero k] (L : ℝ) (hk : ∃ s : ℕ, 1 ≤ s ∧ k = 2 ^ s)
    (hm : 1 ≤ m) (hη : Real.sqrt ((k * (k - 1) : ℕ) : ℝ) < (η : ℝ)) (hL : 3 < L)
    (ε : ℝ) (hε : ε < 1) (hnet : IsEpsNet (Fin k) η ε)
    (ρ : Matrix (SLmod k m) (SLmod k m) ℂ) (hρ : IsDensity ρ) :
    Real.log k - L ^ 2 / (k * (1 - ε) ^ 2) ≤ vonNeumann (Phi k m η L ρ) := by sorry

end ConstructiveMOE
