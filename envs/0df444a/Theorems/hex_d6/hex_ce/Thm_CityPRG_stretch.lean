-- Prove2me | Theorems.hex_d6.hex_ce.Thm_CityPRG_stretch
-- name    : CityPRG.stretch
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-02T23:28:59.350479+00:00
-- url     : https://prove2.me/theorems/d6ce39ee-84e1-550e-98f4-fe9d8da48ad3
-- title:
--   PRG stretch extension
-- statement:
--   For every $G_1:\{0,1\}^s\to\{0,1\}^{s+1}$, length $m$ and distinguisher $D$: $\mathrm{Adv}^{\mathrm{prg}}_{\mathrm{iterG}(G_1,m)}(D)\le\sum_{j<m}\mathrm{Adv}^{\mathrm{prg}}_{G_1}(\mathrm{stretchRed}(G_1,D,j))$.
-- source:
--   Blum, Micali, How to Generate Cryptographically Strong Sequences of Pseudo-Random Bits, SIAM J. Comput. 1984, https://doi.org/10.1137/0213053; Yao, Theory and Applications of Trapdoor Functions, FOCS 1982, https://doi.org/10.1109/SFCS.1982.45

import Mathlib
import Definitions.hex_13.hex_66.Def_CityPRG

namespace CityPRG

/-- **Stretch extension.** For every generator `G₁ : {0,1}^s → {0,1}^(s+1)`, output length
`m` and distinguisher `D` for `m`-bit strings, the advantage of `D` against the iterated
generator `iterG G₁ m` is at most the sum over `j < m` of the advantages against `G₁` of
the fixed reductions `stretchRed G₁ D j`. -/
theorem stretch {s m : ℕ} (G₁ : (Fin s → Bool) → Fin (s + 1) → Bool) (D : Dist m) :
    advPRG (iterG G₁ m) D ≤ ∑ j : Fin m, advPRG G₁ (stretchRed G₁ D j) := by sorry

end CityPRG
