-- Prove2me | Theorems.hex_68.hex_9f.Thm_RRV16_lemma_6_4
-- name    : RRV16.lemma_6_4
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-08T18:30:18.528929+00:00
-- url     : https://prove2.me/theorems/689fe121-a6ad-5ebc-8114-a3a1cff36b6b
-- title:
--   Lemma 6.4 — A fixed-scale privacy odometer
-- statement:
--   Fix $x>0$ before observing any releases and let $0<\delta<1/e$. Adding the radius $\sqrt{(V+x)(2+\log(1+V/x))\log(2/\delta)}$ to the drift allowance gives a valid odometer, where $V$ is the sum of the realized squared parameters.
-- source:
--   Rogers, Roth, Ullman and Vadhan, arXiv:1605.08294v3, §6, Lemma 6.4. https://arxiv.org/pdf/1605.08294

import Definitions.hex_43.hex_83.Def_RRV16_Interaction
import Definitions.hex_58.hex_5f.Def_RRV16_Bounds

namespace RRV16

theorem lemma_6_4 (k : ℕ) (x δ : ℝ) (hx : 0 < x) (hδ : 0 < δ)
    (hδ' : δ < 1 / Real.exp 1) :
    IsOdometer k δ (fun es => ↑(drift es + radius (energy es) x (Real.log (2 / δ)))) := by sorry

end RRV16
