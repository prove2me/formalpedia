-- Prove2me | Theorems.hex_7b.hex_96.Thm_BosonAntiConc_proposition_7
-- name    : BosonAntiConc.proposition_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:27.914693+00:00
-- url     : https://prove2.me/theorems/7b966fb6-5bab-5700-96ae-384cf2b94a60
-- title:
--   Proposition 7 — $\lambda_r^{(i)}\cong\lambda_r^{(j)}$ and $\lambda_r^{(k)}=R_k\circ\cdots\circ R_{r+1}(\lambda_r^{(r)})$
-- statement:
--   Let $m\ge2$.
--
--   1. For every $r\ge0$ and all $i,j\ge r$, the components $\lambda_r^{(i)}\subseteq W_i$ and $\lambda_r^{(j)}\subseteq W_j$ are isomorphic $U(m)$-representations (there is a linear isomorphism intertwining $\omega_i$ and $\omega_j$).
--   2. For every $k$ and every $r<k$,
--   $$\lambda_r^{(k)}=R_k\circ R_{k-1}\circ\cdots\circ R_{r+1}\big(\lambda_r^{(r)}\big).$$
--
--   So every component of $W_k$ is obtained from a top component $\lambda_r^{(r)}=\mathrm{Ker}(L_r)$ by repeated raising.
--
--   **Formalization Note** $R_k\circ\cdots\circ R_{r+1}$ is `raiseFrom m r k`, computed as $R^{k-r}$ in $\mathcal W$ and read off in $W_k$.
--
--   Differences from the source:
--   - encoding: m modes (the decomposition of [23] and d_k^(n) need m ≥ 2) → hypothesis 2 ≤ m; reason: d_k^(n) is undefined at m = 1 and λ_k^(n) is named through it
-- source:
--   H. Mhiri, H. Thomas, L. Monbroussou, U. Chabaud, Z. Holmes, E. Kashefi, Boson sampling beyond the dilute regime: second moments and anti-concentration, arXiv:2604.14323v1, Section B 3, Proposition 7, p. 25

import Mathlib
import Definitions.hex_4f.hex_b9.Def_BosonAntiConc_RepBasics
import Definitions.hex_62.hex_0b.Def_BosonAntiConc_Fock
import Definitions.hex_56.hex_17.Def_BosonAntiConc_Photonic
import Definitions.hex_62.hex_c4.Def_BosonAntiConc_Irreps
import Definitions.hex_ef.hex_04.Def_BosonAntiConc_Special
open Matrix MeasureTheory Filter Topology Asymptotics

namespace BosonAntiConc

/-- **Proposition 7** (arXiv:2604.14323v1, Proposition 7, p. 25). Let `m ≥ 2`. For every `r ≥ 0`,
the components `λ_r^(i)` and `λ_r^(j)` are isomorphic `U(m)`-representations for all `i, j ≥ r`.
Moreover, for every `k` and every `r < k`, `λ_r^(k) = R_k ∘ R_{k−1} ∘ ⋯ ∘ R_{r+1}(λ_r^(r))`. -/
theorem proposition_7 (m : ℕ) (hm : 2 ≤ m) :
    (∀ r i j : ℕ, r ≤ i → r ≤ j →
      SubEquivalent (omegaU m i) (omegaU m j) (lam m i r) (lam m j r)) ∧
    (∀ r k : ℕ, r < k → lam m k r = (lam m r r).map (raiseFrom m r k)) := by sorry

end BosonAntiConc
