-- Prove2me | Theorems.hex_b5.hex_5c.Thm_CityPRG_hybrid
-- name    : CityPRG.hybrid
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-02T23:28:59.464102+00:00
-- url     : https://prove2.me/theorems/b55ce8ff-15e1-5e1a-83ea-7c26206358ea
-- title:
--   Hybrid lemma for many samples
-- statement:
--   For every generator $G$ and $q$-sample distinguisher $D$: $\mathrm{Adv}^{\mathrm{prg}}_{G,q}(D)\le\sum_{j<q}\mathrm{Adv}^{\mathrm{prg}}_G(\mathrm{hybRed}(G,D,j))$.
-- source:
--   Blum, Micali, How to Generate Cryptographically Strong Sequences of Pseudo-Random Bits, SIAM J. Comput. 1984, https://doi.org/10.1137/0213053; Yao, Theory and Applications of Trapdoor Functions, FOCS 1982, https://doi.org/10.1109/SFCS.1982.45

import Mathlib
import Definitions.hex_13.hex_66.Def_CityPRG

namespace CityPRG

/-- **Hybrid lemma for many samples.** For every generator `G` and every distinguisher `D`
on `q` samples, the `q`-sample advantage of `D` is at most the sum over `j < q` of the
single-sample advantages of the fixed hybrid reductions `hybRed G D j`. -/
theorem hybrid {S : Type} [Fintype S] [Nonempty S] {q n : ℕ}
    (G : S → Fin n → Bool) (D : DistQ q n) :
    advPRGq G D ≤ ∑ j : Fin q, advPRG G (hybRed G D j) := by sorry

end CityPRG
