-- Prove2me | Theorems.hex_da.hex_da.Thm_ElliottHalberstam_norm_coupled_le
-- name    : ElliottHalberstam.norm_coupled_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:39:05.672372+00:00
-- url     : https://prove2.me/theorems/dada2242-40e4-55e7-9cba-92f867f1a443
-- title:
--   Decoupling a bilinear sum with a coupled range
-- statement:
--   Let $u, v : \mathbb{N} \to \mathbb{C}$, $D \in \mathbb{N}$ and $K : \mathbb{N} \to \mathbb{N}$ with $K(d) < P$ for all $d$. Then $\big|\sum_{d<D} u_d \sum_{k \le K(d)} v_k\big|$ is at most
--   $$\Big|\sum_{d<D} u_d\frac{K(d)+1}{P}\Big|\Big|\sum_{k<P} v_k\Big| + \sum_{t \ne 0}\frac{|1 - e(-t/P)|^{-1}}{P}\Big(\Big|\sum_{d<D} u_d\Big| + \Big|\sum_{d<D} u_d\, e\Big(-\frac{t(K(d)+1)}{P}\Big)\Big|\Big)\Big|\sum_{k<P} v_k\, e\Big(\frac{tk}{P}\Big)\Big|,$$
--   with $t$ running over $\mathbb{Z}/P$.
--
--   _Role:_ reduces the coupled bilinear sums of the type II estimate to uncoupled ones.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Decoupling.lean#L108-L146

import Mathlib
import Definitions.hex_b0.hex_db.Def_EH_Decoupling

open Finset
open ElliottHalberstam
variable {P : ℕ} [NeZero P]

theorem ElliottHalberstam.norm_coupled_le (u v : ℕ → ℂ) (D : ℕ) (K : ℕ → ℕ) (hK : ∀ d, K d < P) :
    ‖∑ d ∈ range D, u d * ∑ k ∈ range (K d + 1), v k‖ ≤
      ‖∑ d ∈ range D, u d * (((K d + 1 : ℕ) : ℂ) / P)‖ * ‖∑ k ∈ range P, v k‖ +
        ∑ t ∈ univ.erase (0 : ZMod P), ‖(1 - ZMod.stdAddChar (-t) : ℂ)⁻¹‖ / P *
          (‖∑ d ∈ range D, u d‖ * ‖∑ k ∈ range P, v k * ZMod.stdAddChar (t * (k : ZMod P))‖ +
            ‖∑ d ∈ range D, u d * ZMod.stdAddChar (-(t * ((K d + 1 : ℕ) : ZMod P)))‖ *
              ‖∑ k ∈ range P, v k * ZMod.stdAddChar (t * (k : ZMod P))‖) := by sorry
