-- Prove2me | Theorems.hex_6d.hex_5d.Thm_CityPRG_bm_nb
-- name    : CityPRG.bm_nb
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-02T23:28:59.856117+00:00
-- url     : https://prove2.me/theorems/6d5df7d9-73d4-50d5-af12-3bcb9d52c655
-- title:
--   Blum–Micali: next-bit predictors give hardcore predictors
-- statement:
--   For every permutation $f$ of a nonempty finite type, predicate $h$, position $i$ and predictor $P$: $\mathrm{Adv}^{\mathrm{nb}}_{\mathrm{bmGen},i}(P)=\mathrm{Adv}^{\mathrm{hc}}_{f,h}(\mathrm{bmRed}(i,P))$.
-- source:
--   Blum, Micali, How to Generate Cryptographically Strong Sequences of Pseudo-Random Bits, SIAM J. Comput. 1984, https://doi.org/10.1137/0213053; Yao, Theory and Applications of Trapdoor Functions, FOCS 1982, https://doi.org/10.1109/SFCS.1982.45

import Mathlib
import Definitions.hex_13.hex_66.Def_CityPRG

namespace CityPRG

/-- **Blum–Micali: next-bit predictors give hardcore predictors.** Let `f` be a permutation
of a finite type `X` and `h : X → Bool`. For every output length `m`, position `i` and
predictor `P` for bit `i` of the Blum–Micali generator, the next-bit advantage of `P`
equals the hardcore advantage of the fixed reduction `bmRed f h i P`. -/
theorem bm_nb {X : Type} [Fintype X] [Nonempty X] (f : X → X) (hf : Function.Bijective f)
    (h : X → Bool)
    {m : ℕ} (i : Fin m) (P : Pred i.val) :
    advNB (bmGen f h m) i P = advHC f h (bmRed f h i P) := by sorry

end CityPRG
