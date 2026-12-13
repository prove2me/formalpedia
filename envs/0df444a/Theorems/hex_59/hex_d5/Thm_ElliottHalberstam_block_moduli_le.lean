-- Prove2me | Theorems.hex_59.hex_d5.Thm_ElliottHalberstam_block_moduli_le
-- name    : ElliottHalberstam.block_moduli_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:44:10.94937+00:00
-- url     : https://prove2.me/theorems/59d5230c-91cf-50d8-9edd-06185b5d4a42
-- title:
--   One dyadic block of large moduli
-- statement:
--   For $D, U, V \ge 1$ and $N \in \mathbb{N}$,
--   $$\sum_{D<d\le2D}\frac{P_N(d)}{\varphi(d)} \le \mathrm{moduliBlockBound}(D, D, U, V, N),$$
--   where $P_N(d) = \mathop{{\sum}^{*}}\limits_{\chi \bmod d} \big|\sum_{n \le N}\Lambda(n)\chi(n)\big|$ (`primSum`), the sum over primitive characters modulo $d$ and $\mathrm{moduliBlockBound}(D, Q_1, U, V, N) = 4D\,\psi(V) + 8D^2 U(\log N + \psi(V)) + (\lfloor\log_2 N\rfloor + 1)(2 + \log(N+1))\log N\,\big(14N/Q_1 + 18N/\sqrt V + 16N/\sqrt U + 20D\sqrt N\big)$, with $\psi(V) = \sum_{e \le V}\Lambda(e)$.
--
--   _Role:_ the bound for one dyadic range of moduli in the large-moduli estimate.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LargeModuli.lean#L33-L60

import Mathlib
import Definitions.hex_d7.hex_b6.Def_EH_LargeModuli

open Finset ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.block_moduli_le {D U V : ℕ} (hD : 1 ≤ D) (hU : 1 ≤ U) (hV : 1 ≤ V) (N : ℕ) :
    ∑ d ∈ Ioc D (2 * D), ((d.totient : ℝ))⁻¹ * primSum N d ≤ moduliBlockBound D D U V N := by sorry
