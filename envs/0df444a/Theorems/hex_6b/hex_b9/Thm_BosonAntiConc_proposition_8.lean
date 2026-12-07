-- Prove2me | Theorems.hex_6b.hex_b9.Thm_BosonAntiConc_proposition_8
-- name    : BosonAntiConc.proposition_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:58.817459+00:00
-- url     : https://prove2.me/theorems/6bb923ed-30b4-5e00-991b-a2efbbe9b682
-- title:
--   Proposition 8 — $L_{k+1}R_{k+1}=\beta_{r,k}$ and $R_kL_k=\beta_{r,k-1}$ on $\lambda_r^{(k)}$
-- statement:
--   Let $m\ge2$ and $0\le r\le k$. On the component $\lambda_r^{(k)}\subseteq W_k$ the two compositions of the ladder maps act as scalars:
--   $$L_{k+1}\circ R_{k+1}=\beta_{r,k}\,I,\qquad R_k\circ L_k=\beta_{r,k-1}\,I,\qquad \beta_{r,k}=(k-r+1)(m+r+k),$$
--   so $\beta_{r,k-1}=(k-r)(m+r+k-1)$ (which vanishes at $r=k$, consistently with Proposition 6).
--
--   These eigenvalues produce the coefficients $\alpha_{r,j+1,n}$ of the recursive projection (Theorem 4).
--
--   **Formalization Note** Both compositions are evaluated in $\mathcal W$ on the sector $W_k$, where $L=0$ on $W_0$, so the case $k=0$ (with $R_0L_0=0$) is included.
--
--   Differences from the source:
--   - encoding: m modes (the decomposition of [23] and d_k^(n) need m ≥ 2) → hypothesis 2 ≤ m; reason: d_k^(n) is undefined at m = 1 and λ_k^(n) is named through it
-- source:
--   H. Mhiri, H. Thomas, L. Monbroussou, U. Chabaud, Z. Holmes, E. Kashefi, Boson sampling beyond the dilute regime: second moments and anti-concentration, arXiv:2604.14323v1, Section B 3, Proposition 8, p. 26

import Mathlib
import Definitions.hex_4f.hex_b9.Def_BosonAntiConc_RepBasics
import Definitions.hex_62.hex_0b.Def_BosonAntiConc_Fock
import Definitions.hex_56.hex_17.Def_BosonAntiConc_Photonic
import Definitions.hex_62.hex_c4.Def_BosonAntiConc_Irreps
import Definitions.hex_ef.hex_04.Def_BosonAntiConc_Special
open Matrix MeasureTheory Filter Topology Asymptotics

namespace BosonAntiConc

/-- **Proposition 8** (arXiv:2604.14323v1, Proposition 8, p. 26). Let `m ≥ 2` and `0 ≤ r ≤ k`. On
`λ_r^(k)`, `L_{k+1} ∘ R_{k+1}` acts as `β_{r,k} · I` and `R_k ∘ L_k` acts as `β_{r,k−1} · I`, where
`β_{r,k} = (k − r + 1)(m + r + k)` (so `β_{r,k−1} = (k − r)(m + r + k − 1)`). Both are computed in
`𝒲` on the sector `W_k` (with `L = 0` on `W_0`). -/
theorem proposition_8 (m : ℕ) (hm : 2 ≤ m) (r k : ℕ) (hrk : r ≤ k) (X : Op m k)
    (hX : X ∈ lam m k r) :
    (Lop m * Rop m) (DirectSum.of (fun n => Op m n) k X) =
      DirectSum.of (fun n => Op m n) k
        ((((k : ℂ) - r + 1) * ((m : ℂ) + r + k)) • X) ∧
    (Rop m * Lop m) (DirectSum.of (fun n => Op m n) k X) =
      DirectSum.of (fun n => Op m n) k
        ((((k : ℂ) - r) * ((m : ℂ) + r + k - 1)) • X) := by sorry

end BosonAntiConc
