-- Prove2me | Theorems.hex_7d.hex_57.Thm_CityPRG_yao
-- name    : CityPRG.yao
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-02T23:28:59.403558+00:00
-- url     : https://prove2.me/theorems/7d5720c7-0d4d-5ca0-89a4-4cd4a16b4d49
-- title:
--   Yao: next-bit unpredictability implies pseudorandomness
-- statement:
--   For every nonempty finite seed type, generator $G$ and distinguisher $D$: $\mathrm{Adv}^{\mathrm{prg}}_G(D)\le\sum_{i<n}\mathrm{Adv}^{\mathrm{nb}}_{G,i}(\mathrm{yaoPred}(D,i))$.
-- source:
--   Blum, Micali, How to Generate Cryptographically Strong Sequences of Pseudo-Random Bits, SIAM J. Comput. 1984, https://doi.org/10.1137/0213053; Yao, Theory and Applications of Trapdoor Functions, FOCS 1982, https://doi.org/10.1109/SFCS.1982.45

import Mathlib
import Definitions.hex_13.hex_66.Def_CityPRG

namespace CityPRG

/-- **Yao: next-bit unpredictability implies pseudorandomness.** For every finite nonempty seed
type `S`, generator `G : S → {0,1}^n` and distinguisher `D`, the PRG advantage of `D` is at most
the sum over positions `i` of the next-bit advantages of the fixed predictors
`yaoPred D i`. -/
theorem yao {S : Type} [Fintype S] [Nonempty S] {n : ℕ} (G : S → Fin n → Bool)
    (D : Dist n) :
    advPRG G D ≤ ∑ i : Fin n, advNB G i (yaoPred D i) := by sorry

end CityPRG
