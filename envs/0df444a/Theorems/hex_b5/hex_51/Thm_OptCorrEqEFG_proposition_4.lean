-- Prove2me | Theorems.hex_b5.hex_51.Thm_OptCorrEqEFG_proposition_4
-- name    : OptCorrEqEFG.proposition_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:47:42.32641+00:00
-- url     : https://prove2.me/theorems/b551763c-2bd6-52ca-b65c-046520b50e8a
-- title:
--   Proposition 4 — a true QBF Φ gives an NFCE of G_Φ with expected objective 1
-- statement:
--   Let $\Phi$ be a true quantified Boolean formula with $n\ge1$ variables. There is a correlation plan $\mu$ of $G_\Phi$ that is an NFCE with expected objective value $\mathbb E_\mu(\omega)=1$.
--
--   Differences from the source:
--   - reading: arbitrary objective value per leaf → an extra objective player with no decision node whose payoff is the objective value; ω = that payoff; reason: footnote 3 (p. 10)
--   - encoding: Φ over x_1, …, x_n → hypothesis 1 ≤ n; reason: for n = 0, G_Φ is undefined (chance root without successors)
--   - encoding: conditional expectations E_μ(U_i | ·) (quotients by the probability of the event) → inequalities multiplied out by the common denominator; reason: equivalent when the event has positive probability; when it has probability 0 the quotients are undefined and both sides are 0
--   - encoding: players, information sets and literals of G_Φ → numbered players, information sets and actions; reason: Lean convention
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Proposition 4, p. 30

import Mathlib
import Definitions.hex_df.hex_fb.Def_OptCorrEqEFG_QBFGame
import Definitions.hex_28.hex_45.Def_OptCorrEqEFG_CorrEq

set_option autoImplicit false

namespace OptCorrEqEFG

/-- **Proposition 4** (Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Proposition 4, p. 30). Let `Φ` be a true quantified boolean formula.
There is an NFCE in `G_Φ` with expected objective value `1`.

**Formalization Note.** The NFCE is a correlation plan of `G_Φ` (Appendix B.1, multiplied out)
and the objective is `objΦ` (footnote 3). `G_Φ` needs `n ≥ 1` (with no variable the chance root
has no successor). -/
theorem proposition_4 (Φ : DNFQBF) (hn : 1 ≤ Φ.n) (hΦ : Φ.IsTrue) :
    ∃ μ : Φ.game.Prof → ℝ, Φ.game.IsPlan μ ∧ Φ.game.IsNFCE μ ∧
      Φ.game.expObj μ Φ.objΦ = 1 := by sorry

end OptCorrEqEFG
