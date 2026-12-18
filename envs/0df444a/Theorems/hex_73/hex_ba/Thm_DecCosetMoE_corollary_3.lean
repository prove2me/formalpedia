-- Prove2me | Theorems.hex_73.hex_ba.Thm_DecCosetMoE_corollary_3
-- name    : DecCosetMoE.corollary_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:43:55.723192+00:00
-- url     : https://prove2.me/theorems/73ba3b04-5fc9-52b9-8d3a-e94a4cc0b8d5
-- title:
--   Corollary 3 (Post-split auxiliary information)
-- statement:
--   In Decisional-Coset-MOE, after $(u,v)$ is sampled let the challenger run an arbitrary, possibly inefficient, randomized classical algorithm $(z_B,z_C)\leftarrow\mathrm{Post}(A,u,v)$ (not seeing $s,t$ or the registers; outputs arbitrarily correlated) and send $(u,v,z_B)$ to $B$ and $(u,v,z_C)$ to $C$. For every $n\ge1$ and every unbounded triplet, $\Pr[\mathrm{win}]\le\frac12+\frac12\sqrt{2^{2n}/((2^{2n}-1)(2^{2n-1}-1))}$.
--
--   Differences from the source:
--   - reading: n = n(λ) a polynomial (the experiment samples from A∖{0}, A^⊥∖{0}) → n ≥ 1; reason: for n = 0 the sampling sets are empty and the experiment is undefined; every λ is covered through its n
--   - encoding: arbitrary finite-dimensional Hilbert spaces H_B, H_C → ℂ^{dB}, ℂ^{dC} for arbitrary dB, dC (index types Fin dB, Fin dC); reason: every finite-dimensional space is isomorphic to some ℂ^d; no instance changes
--   - encoding: an arbitrary randomized classical algorithm Post(A, u, v) → an arbitrary probability mass function on Z_B × Z_C for each (A, u, v), for arbitrary types Z_B, Z_C; reason: the output distribution of any classical algorithm is such a mass function (countable support)
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Corollary 3, p. 72

import Mathlib
import Definitions.hex_75.hex_a9.Def_DecCosetMoE_UE

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

/-- **Corollary 3 (Post-split auxiliary information)** (arXiv:2608.18841v2, Corollary 3, p. 72).
Consider Decisional-Coset-MOE where, after `(u, v)` is sampled, the challenger runs an arbitrary,
possibly inefficient, randomized classical algorithm `(z_B, z_C) ← Post(A, u, v)` (which sees
neither `s, t` nor the split registers; its two outputs may be arbitrarily correlated) and sends
`(u, v, z_B)` to `B` and `(u, v, z_C)` to `C`. Then for every `n ≥ 1` and every triplet of
adversaries, `Pr[win] ≤ 1/2 + (1/2)·√(2^{2n} / ((2^{2n} − 1)(2^{2n−1} − 1)))`. -/
theorem corollary_3 (n : ℕ) (hn : 1 ≤ n) {ZB ZC : Type}
    (Post : Finset (F2V (2 * n)) → F2V (2 * n) → F2V (2 * n) → PMF (ZB × ZC))
    (Adv : MoEAdvPost n ZB ZC) (hAdv : Adv.Valid) :
    dcmoeWinPost Post Adv ≤ 1 / 2 + epsDCMOE n := by sorry

end DecCosetMoE
