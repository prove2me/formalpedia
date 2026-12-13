-- Prove2me | Theorems.hex_a9.hex_d7.Thm_ElliottHalberstam_sum_stdAddChar_indicator
-- name    : ElliottHalberstam.sum_stdAddChar_indicator
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:38:21.959572+00:00
-- url     : https://prove2.me/theorems/a9d741c9-af01-5f0b-b948-e0b97c35168e
-- title:
--   Orthogonality: additive characters detect k ≤ K
-- statement:
--   For natural $k, K < P$,
--   $$\sum_{t \in \mathbb{Z}/P}\Big(\sum_{j=0}^{K} e\Big(-\frac{tj}{P}\Big)\Big)\, e\Big(\frac{tk}{P}\Big) = \begin{cases} P & k \le K,\\ 0 & k > K,\end{cases}$$
--   where $e(t/P)$ is the standard additive character of $\mathbb{Z}/P$.
--
--   _Role:_ the identity that removes the coupling $k \le K(d)$ in bilinear sums.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Decoupling.lean#L30-L52

import Mathlib
import Definitions.hex_b0.hex_db.Def_EH_Decoupling

open Finset
open ElliottHalberstam
variable {P : ℕ} [NeZero P]

theorem ElliottHalberstam.sum_stdAddChar_indicator {k K : ℕ} (hk : k < P) (hK : K < P) :
    ∑ t : ZMod P, (∑ j ∈ range (K + 1), ZMod.stdAddChar (-(t * (j : ZMod P)))) *
        ZMod.stdAddChar (t * (k : ZMod P)) = if k ≤ K then (P : ℂ) else 0 := by sorry
