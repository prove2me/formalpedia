-- Prove2me | Theorems.hex_96.hex_db.Thm_CKKSPrecision_FourierUnits_Aux_conjugateProduct_unit
-- name    : CKKSPrecision.FourierUnits.Aux.conjugateProduct_unit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:03:11.166823+00:00
-- url     : https://prove2.me/theorems/96dbaf95-b2a3-4586-93f0-a89066e28e10
-- title:
--   Products of conjugates of $u_0$ are integral units
-- statement:
--   Let $r\ge2$ be a power of two, $m=4r$, $R=\mathbb Z[\zeta_m]$, $\tau(\zeta)=\zeta^5$ and $u_0=\zeta^{-2}(1-\zeta^5)/(1-\zeta)$. For every integer vector $n=(n_0,\dots,n_{r-1})\in\mathbb Z^r$, the element
--
--   $$
--   u(n)=\prod_{k=0}^{r-1}\tau^{-k}(u_0)^{n_k}
--   $$
--
--   of $K=\mathbb Q(\zeta_m)$ lies in $R^\times$: there is a unit of the ring $R$ whose image in $K$ is $u(n)$.
--
--   This is the statement of Section 4.2 of the source that negative exponents are allowed because every factor is a unit: $u_0=\zeta^{-2}(1+\zeta+\zeta^2+\zeta^3+\zeta^4)$ and its inverse $\zeta^2(1-\zeta)/(1-\zeta^5)$ are both in $R$ since $5$ is invertible modulo $m$, and the Galois automorphisms preserve $R$.
-- source:
--   Liang, Liu, Fang, Ding, A New Approach to Reducing Modulus Requirements in Homomorphic Computation: Precision Allocation in CKKS, STOC 2027 submission #148, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/148.pdf, Section 4.2, p. 8, equation (8) and Theorem 4.1 (u(n) in R^x)

import Definitions.hex_45.hex_3d.Def_CKKSPrecision_FourierUnits_fourier_construction

set_option autoImplicit false

namespace CKKSPrecision.FourierUnits.Aux

open CKKSPrecision.FourierUnits

theorem conjugateProduct_unit (r : ℕ+) (hr : 2 ≤ (r : ℕ)) (hp : ∃ q : ℕ, (r : ℕ) = 2 ^ q)
    (n : Fin (r : ℕ) → ℤ) :
    ∃ u : (R (conductor r))ˣ, ((u : R (conductor r)) : K (conductor r)) = conjugateProduct r n := by sorry

end CKKSPrecision.FourierUnits.Aux
