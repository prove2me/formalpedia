-- Prove2me | Theorems.hex_81.hex_19.Thm_ElliottHalberstam_primSum_small_le
-- name    : ElliottHalberstam.primSum_small_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:48:58.306202+00:00
-- url     : https://prove2.me/theorems/8119a053-e45c-5db1-8a6e-8b96cf8476a3
-- title:
--   Small moduli: P_N(d)/φ(d) ≤ d E_ψ(x; d)
-- statement:
--   For $d \ge 2$ and real $x$, with $N = \lfloor x \rfloor$,
--   $$\frac{P_N(d)}{\varphi(d)} \le d\,E_\psi(x;d),$$
--   where $P_N(d) = \mathop{{\sum}^{*}}\limits_{\chi \bmod d} \big|\sum_{n \le N}\Lambda(n)\chi(n)\big|$ (`primSum`), the sum over primitive characters modulo $d$.
--
--   _Role:_ lets the small moduli be handled by the Siegel–Walfisz theorem.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Master.lean#L25-L44

import Mathlib
import Definitions.hex_d7.hex_b6.Def_EH_LargeModuli
import Definitions.hex_02.hex_0f.Def_EH_Conductor

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.primSum_small_le {d : ℕ} (hd : 2 ≤ d) (x : ℝ) :
    ((d.totient : ℝ))⁻¹ * primSum ⌊x⌋₊ d ≤ d * EPsi x d := by sorry
