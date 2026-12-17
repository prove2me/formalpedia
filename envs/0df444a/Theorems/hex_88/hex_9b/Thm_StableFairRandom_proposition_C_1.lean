-- Prove2me | Theorems.hex_88.hex_9b.Thm_StableFairRandom_proposition_C_1
-- name    : StableFairRandom.proposition_C_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:50:25.962195+00:00
-- url     : https://prove2.me/theorems/889b5393-c10c-5b20-805b-313d7171dd11
-- title:
--   Proposition C.1 — a non-M♮ rationalization of the same weak order changes fractional choice
-- statement:
--   There exist a weak order $\succsim$ on $2^E$, an M♮-concave rationalization $v$ of $\succsim$, a rationalization $u$ of $\succsim$ that is not M♮-concave, and an availability vector $x\in[0,1]^E$ such that $\bar C_v(x)\ne\bar C_u(x)$.
--
--   Differences from the source:
--   - reading: there exist a finite set $E$ and … → $E$ = `Fin 3` (the proof's $\{a,b,c\}$), the rest existential; reason: a witness ground set; it implies the existential statement
--   - encoding: subsets $X\subseteq E$ and a weak order on $2^E$ → indicator vectors in $\{0,1\}^E\subseteq\mathbb Z^E$; a rationalization is real exactly on $\{0,1\}^E$ and $-\infty$ elsewhere; the weak order is a relation on $\mathbb Z^E$ constrained only on $\{0,1\}^E$; reason: the paper identifies binary bundles with sets of partners when $q=1$ (p. 5); same instances
--   - encoding: concave closure $\bar v(z)=\max\{E_\mu[v(X)] : \mu\in\Delta(\mathrm{dom}\,v), E_\mu[X]=z\}$, $-\infty$ if no lottery (eq. (1)) → `ConstrainedTrading.concaveExt v z`, an `EReal` supremum over finite convex representations of $z$ by integer points; reason: dom $v$ is finite, so the supremum is attained and equals the maximum; both are $-\infty$ off conv dom $v$
-- source:
--   Imamura and Kawase, Stable and Fair Random Allocations in a Two-Sided Discrete-Concave Market, arXiv:2606.18574v2, Proposition C.1, p. 32

import Mathlib
import Definitions.hex_28.hex_18.Def_ConstrainedTrading_MNatConcave
import Definitions.hex_01.hex_95.Def_StableFairRandom_Choice
import Definitions.hex_fa.hex_07.Def_StableFairRandom_Rationalization

namespace StableFairRandom

open ConstrainedTrading

/-- **Proposition C.1** (Imamura and Kawase, arXiv:2606.18574v2, Proposition C.1, p. 32).
There exist a weak order `≿` on `2^E`, an M♮-concave rationalization `v` of `≿`, a
rationalization `u` of `≿` that is not M♮-concave, and an availability vector
`x ∈ [0,1]^E` such that `C̄_v(x) ≠ C̄_u(x)`.

**Formalization Note.** The ground set is `E = Fin 3` (the proof's `{a, b, c}`); subsets are
indicator vectors in `{0,1}^E` and a valuation on `2^E` is `−∞` off `{0,1}^E` (`q = 1`).
`C̄_h` is `fracChoice h` (argmax of the concave closure over `0 ≤ z ≤ x`). -/
theorem proposition_C_1 :
    ∃ (R : (Fin 3 → ℤ) → (Fin 3 → ℤ) → Prop) (v u : (Fin 3 → ℤ) → WithBot ℝ)
      (x : Fin 3 → ℝ),
      IsWeakOrderOnSubsets R ∧ IsRationalization R v ∧ MNatConcave v ∧
      IsRationalization R u ∧ ¬ MNatConcave u ∧
      (0 ≤ x ∧ x ≤ 1) ∧ fracChoice v x ≠ fracChoice u x := by sorry

end StableFairRandom
