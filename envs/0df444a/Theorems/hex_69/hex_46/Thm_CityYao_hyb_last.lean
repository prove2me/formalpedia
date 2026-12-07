-- Prove2me | Theorems.hex_69.hex_46.Thm_CityYao_hyb_last
-- name    : CityYao.hyb_last
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:24:18.104349+00:00
-- url     : https://prove2.me/theorems/6946d20f-c9e3-5a0d-b14d-8353fb472323
-- title:
--   Last hybrid equals the simulation
-- statement:
--   For a well-formed circuit $C$, input $x$ and distinguisher $D$, the probability that $D$ accepts hybrid $n+G$ (all rows under inactive keys fresh) equals exactly the probability that $D$ accepts `sim F C (C(x))`, the simulator's output on the circuit and the output alone.
-- source:
--   Lindell–Pinkas, A Proof of Security of Yao's Protocol for Two-Party Computation, J. Cryptology 22 (2009), https://eprint.iacr.org/2004/175

import Mathlib
import Definitions.hex_79.hex_3f.Def_CityYao

namespace CityYao

/-- **Last hybrid equals the simulation.** For a well-formed circuit, in hybrid `n + G` every
row encrypted under an inactive key is fresh, and `D` accepts it with exactly the probability
it accepts `sim F C (C(x))`. -/
theorem hyb_last {n G m κ : ℕ} (F : Key κ → Tw G → Lab κ) (C : Circuit n G m)
    (hC : C.WF) (x : Fin n → Bool) (D : Dist (GC n G m κ)) :
    hybProb F C x D (n + G) =
      prob (fun q : D.Ω × SimCoins n G κ => D.run q.1 (sim F C (eval C x) q.2) = true) := by
  sorry

end CityYao
