-- Prove2me | Theorems.hex_6c.hex_af.Thm_BosonAntiConc_proposition_6
-- name    : BosonAntiConc.proposition_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:25.866916+00:00
-- url     : https://prove2.me/theorems/6caff046-2861-52a4-a0b4-581e37ae3f47
-- title:
--   Proposition 6 — $\mathrm{Ker}(L_k)=\lambda_k^{(k)}$
-- statement:
--   Let $m\ge2$. The kernel of the lowering map $L_k:W_k\to W_{k-1}$ is the top irreducible component of $W_k$:
--   $$\mathrm{Ker}(L_k)=\lambda_k^{(k)}\qquad(k\ge1),$$
--   and for $k=0$, where $L_0=0$, the whole sector is the single component, $W_0=\lambda_0^{(0)}$.
--
--   Here $\lambda_k^{(k)}$ is the irreducible component of $W_k$ of dimension $d_k^{(k)}$, defined from the $U(m)$-action alone.
--
--   **Formalization Note** `lowerMap m k` is the paper's $L_{k+1}$, so the first clause reads $\mathrm{Ker}(L_{k+1})=\lambda_{k+1}^{(k+1)}$ for $k\in\mathbb N$.
--
--   Differences from the source:
--   - encoding: m modes (the decomposition of [23] and d_k^(n) need m ≥ 2) → hypothesis 2 ≤ m; reason: d_k^(n) = (2k+m−1)/(m−1)·C(k+m−2,k)² is undefined at m = 1, and λ_k^(n) is named through it
--   - encoding: L_k : W_k → W_{k−1}, R_k : W_{k−1} → W_k for k ≥ 1 → lowerMap m k = L_{k+1}, raiseMap m k = R_{k+1} for k ∈ ℕ; reason: index shift; the paper's k = 0 case involves no W_{−1} and is vacuous
-- source:
--   H. Mhiri, H. Thomas, L. Monbroussou, U. Chabaud, Z. Holmes, E. Kashefi, Boson sampling beyond the dilute regime: second moments and anti-concentration, arXiv:2604.14323v1, Section B 3, Proposition 6, p. 24

import Mathlib
import Definitions.hex_4f.hex_b9.Def_BosonAntiConc_RepBasics
import Definitions.hex_62.hex_0b.Def_BosonAntiConc_Fock
import Definitions.hex_56.hex_17.Def_BosonAntiConc_Photonic
import Definitions.hex_62.hex_c4.Def_BosonAntiConc_Irreps
import Definitions.hex_ef.hex_04.Def_BosonAntiConc_Special
open Matrix MeasureTheory Filter Topology Asymptotics

namespace BosonAntiConc

/-- **Proposition 6** (arXiv:2604.14323v1, Proposition 6, p. 24). For `m ≥ 2`, the kernel of the
lowering map `L_k` is the top irreducible component of `W_k`: `Ker(L_k) = λ_k^(k)` for every
`k ≥ 1` (`lowerMap m k` is `L_{k+1}`); for `k = 0`, where `L_0 = 0`, `W_0 = λ_0^(0)`. -/
theorem proposition_6 (m : ℕ) (hm : 2 ≤ m) :
    (∀ k : ℕ, LinearMap.ker (lowerMap m k) = lam m (k + 1) (k + 1)) ∧ lam m 0 0 = ⊤ := by sorry

end BosonAntiConc
