-- Prove2me | Theorems.hex_99.hex_7e.Thm_OptCorrEqEFG_proposition_5
-- name    : OptCorrEqEFG.proposition_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:47:48.187807+00:00
-- url     : https://prove2.me/theorems/997e8683-b00a-5279-a118-aa0d66bb16b2
-- title:
--   Proposition 5 — an NFCE of G_Φ with objective value 1 makes Φ true
-- statement:
--   Let $\Phi$ be a quantified Boolean formula and $\mu$ an NFCE of $G_\Phi$ with objective value $\mathbb E_\mu(\omega)=1$. Then $\Phi$ is true.
--
--   Differences from the source:
--   - reading: arbitrary objective value per leaf → an extra objective player with no decision node whose payoff is the objective value; ω = that payoff; reason: footnote 3 (p. 10)
--   - encoding: conditional expectations E_μ(U_i | ·) (quotients by the probability of the event) → inequalities multiplied out by the common denominator; reason: equivalent when the event has positive probability; when it has probability 0 the quotients are undefined and both sides are 0
--   - encoding: players, information sets and literals of G_Φ → numbered players, information sets and actions; reason: Lean convention
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Proposition 5, p. 30

import Mathlib
import Definitions.hex_df.hex_fb.Def_OptCorrEqEFG_QBFGame
import Definitions.hex_28.hex_45.Def_OptCorrEqEFG_CorrEq

set_option autoImplicit false

namespace OptCorrEqEFG

/-- **Proposition 5** (Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Proposition 5, p. 30). Let `Φ` be a quantified boolean formula and
`μ` be a NFCE in `G_Φ` with objective value `1`. Then `Φ` is true.

**Formalization Note.** `μ` is a correlation plan of `G_Φ` that is an NFCE (Appendix B.1,
multiplied out) with `E_μ(objΦ) = 1`. -/
theorem proposition_5 (Φ : DNFQBF) (μ : Φ.game.Prof → ℝ) (hμ : Φ.game.IsPlan μ)
    (hNFCE : Φ.game.IsNFCE μ) (hval : Φ.game.expObj μ Φ.objΦ = 1) :
    Φ.IsTrue := by sorry

end OptCorrEqEFG
