-- Prove2me | Theorems.hex_a5.hex_f3.Thm_CityMoE_bb84_overlap
-- name    : CityMoE.bb84_overlap
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:29:55.093304+00:00
-- url     : https://prove2.me/theorems/a5f319b7-811f-5623-9d45-33723a774719
-- title:
--   Overlap of the BB84 winning projectors: $\|\Pi^\theta\Pi^{\theta'}\|^2\le 2^{-d_H(\theta,\theta')}$
-- statement:
--   Let $\theta,\theta'\in\{0,1\}^n$, let $\{P_x\}_x$, $\{P'_x\}_x$ be projective measurements on $\mathbb{C}^B$ and $\{Q_x\}_x$, $\{Q'_x\}_x$ projective measurements on $\mathbb{C}^C$, all with outcomes $x\in\{0,1\}^n$. Write $\Pi:=\Pi^\theta(P,Q)$ and $\Pi':=\Pi^{\theta'}(P',Q')$. Then
--
--   $$(\Pi\,\Pi')^\dagger(\Pi\,\Pi')\;\le\;2^{-d_H(\theta,\theta')}\cdot 1,$$
--
--   i.e. $\|\Pi\,\Pi'\|\le 2^{-d_H(\theta,\theta')/2}$, where $d_H$ is the Hamming distance.
-- source:
--   Tomamichel–Fehr–Kaniewski–Wehner, A monogamy-of-entanglement game with applications to device-independent quantum cryptography, New J. Phys. 15 (2013), https://arxiv.org/abs/1210.4359, proof of Theorem 3

import Mathlib
import Definitions.hex_13.hex_9f.Def_CityMoE

namespace CityMoE

open scoped BigOperators Matrix ComplexOrder

/-- **Overlap of BB84 winning projectors** (Tomamichel–Fehr–Kaniewski–Wehner 2013, proof of
Theorem 3). For basis strings `θ, θ'` and projective measurements `PB, PB'` on `B` and
`PC, PC'` on `C`, the winning operators `Π = winOp θ PB PC` and `Π' = winOp θ' PB' PC'` satisfy
`‖Π Π'‖ ≤ 2^{-d/2}`, where `d` is the Hamming distance of `θ` and `θ'`; in Loewner form,
`(Π Π')ᴴ (Π Π') ≤ 2^{-d} • 1`. -/
theorem bb84_overlap {n : ℕ} {B C : Type} [Fintype B] [DecidableEq B] [Fintype C]
    [DecidableEq C] (θ θ' : Reg n)
    (PB PB' : Reg n → Matrix B B ℂ) (PC PC' : Reg n → Matrix C C ℂ)
    (hB : IsPVM PB) (hB' : IsPVM PB') (hC : IsPVM PC) (hC' : IsPVM PC') :
    ((((1 / 2 : ℝ) ^ hammingDist θ θ' : ℝ) : ℂ) •
        (1 : Matrix (Reg n × B × C) (Reg n × B × C) ℂ) -
      (winOp θ PB PC * winOp θ' PB' PC')ᴴ * (winOp θ PB PC * winOp θ' PB' PC')).PosSemidef := by
  sorry

end CityMoE
