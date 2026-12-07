-- Prove2me | Theorems.hex_5b.hex_cc.Thm_CityYao_hyb_step
-- name    : CityYao.hyb_step
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:24:18.236346+00:00
-- url     : https://prove2.me/theorems/5bcc007f-9bba-569e-afb0-e0183dc4249f
-- title:
--   Hybrid step: one wire's inactive key replaced by randomness
-- statement:
--   For a well-formed circuit $C$, input $x$, distinguisher $D$ and wire $i$, let $P_j$ be the probability that $D$ accepts hybrid $j$, in which every garbled row encrypted under the inactive key (the key of the value not carried on input $x$) of a wire with index $<j$ is replaced by a fresh uniform label. Then $|P_i-P_{i+1}|\le\mathrm{Adv}^{\mathrm{prf}}_F(\mathrm{privRed}_{F,C,x,D,i})$, where `privRed` is the fixed reduction that samples all coins itself and uses its oracle table in place of $F$ under the inactive key of wire $i$.
-- source:
--   Lindell–Pinkas, A Proof of Security of Yao's Protocol for Two-Party Computation, J. Cryptology 22 (2009), https://eprint.iacr.org/2004/175, Lemma 3 (hybrid argument)

import Mathlib
import Definitions.hex_79.hex_3f.Def_CityYao

namespace CityYao

/-- **Hybrid step.** For a well-formed circuit, consecutive hybrids `i` and `i + 1` differ by at
most the PRF advantage of the fixed reduction `privRed F C x D i`. -/
theorem hyb_step {n G m κ : ℕ} (F : Key κ → Tw G → Lab κ) (C : Circuit n G m)
    (hC : C.WF) (x : Fin n → Bool) (D : Dist (GC n G m κ)) (i : Fin (n + G)) :
    |hybProb F C x D i.val - hybProb F C x D (i.val + 1)| ≤ advPRF F (privRed F C x D i) := by
  sorry

end CityYao
