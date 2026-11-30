-- Prove2me | Theorems.hex_9a.hex_99.Thm_CKKSPrecision_FourierUnits_Aux_slots_tau_zpow
-- name    : CKKSPrecision.FourierUnits.Aux.slots_tau_zpow
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:03:14.495688+00:00
-- url     : https://prove2.me/theorems/9a998a9d-f97d-4a62-a50e-a82518118c76
-- title:
--   Slot embeddings intertwine $\tau$ with a cyclic shift
-- statement:
--   Let $r\ge2$ be a power of two, $m=4r$, $K=\mathbb Q(\zeta_m)$, $\tau\in\operatorname{Gal}(K/\mathbb Q)$ with $\tau(\zeta)=\zeta^5$, and $\sigma_j(\zeta)=\zeta^{5^j}$ the slot embeddings. For every integer $k$ and slots $j,j'\in\{0,\dots,r-1\}$ with $j'\equiv j+k\pmod r$, and every $z\in K$,
--
--   $$
--   \sigma_j\bigl(\tau^{k}(z)\bigr)=\sigma_{j'}(z).
--   $$
--
--   This is the identity $\sigma_j\circ\tau^{-k}=\sigma_{j-k}$ used in equation (8) of the source to turn products of conjugates into a circular convolution. It holds because $5$ has order $r$ modulo $4r$, so $\sigma_j\circ\tau^k$ is the embedding $\zeta\mapsto\zeta^{5^{j+k}}$ and the exponent only matters modulo $r$.
-- source:
--   Liang, Liu, Fang, Ding, A New Approach to Reducing Modulus Requirements in Homomorphic Computation: Precision Allocation in CKKS, STOC 2027 submission #148, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/148.pdf, Section 4.2, p. 8, equation (8): sigma_j(tau^{-k}(u_0)) = sigma_{j-k}(u_0)

import Definitions.hex_45.hex_3d.Def_CKKSPrecision_FourierUnits_fourier_construction

set_option autoImplicit false

namespace CKKSPrecision.FourierUnits.Aux

open CKKSPrecision.FourierUnits

theorem slots_tau_zpow (r : ℕ+) (hr : 2 ≤ (r : ℕ)) (hp : ∃ q : ℕ, (r : ℕ) = 2 ^ q)
    (k : ℤ) (j j' : Fin (r : ℕ)) (hj : (j'.val : ℤ) ≡ (j.val : ℤ) + k [ZMOD ((r : ℕ) : ℤ)])
    (z : K (conductor r)) :
    slots r j (((tau r) ^ k) z) = slots r j' z := by sorry

end CKKSPrecision.FourierUnits.Aux
