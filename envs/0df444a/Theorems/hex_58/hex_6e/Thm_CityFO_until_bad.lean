-- Prove2me | Theorems.hex_58.hex_6e.Thm_CityFO_until_bad
-- name    : CityFO.until_bad
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:56.14151+00:00
-- url     : https://prove2.me/theorems/586e54b6-6eb4-58dc-975a-ee18668ab424
-- title:
--   Identical until bad
-- statement:
--   Let $W$ be a finite type, $c_w$ ($w\in W$) oracle computations with Boolean output, $O_1,O_2$ oracles indexed by $w$ and $\mathrm{bad}(w,q)$ a predicate such that $O_1(w,q)=O_2(w,q)$ whenever $\neg\mathrm{bad}(w,q)$. Then $$\Big|\Pr_w[c_w^{O_1(w)}=1]-\Pr_w[c_w^{O_2(w)}=1]\Big|\le\Pr_w[\text{some query of }c_w^{O_1(w)}\text{ is bad}].$$
-- source:
--   Fundamental lemma of game playing: M. Bellare, P. Rogaway, The security of triple encryption and a framework for code-based game-playing proofs, EUROCRYPT 2006, https://eprint.iacr.org/2004/331 (Lemma 2), in query-tree form.

import Mathlib
import Definitions.hex_be.hex_b4.Def_CityFO

namespace CityFO

/-- **Identical until bad.** If two oracles agree on every query that is not bad, then the
probabilities that an oracle computation outputs `true` against them differ by at most the
probability that, run against the first oracle, it makes a bad query. -/
theorem until_bad {Q R W : Type} [Fintype W] (c : W → OComp Q R Bool) (O₁ O₂ : W → Q → R)
    (bad : W → Q → Prop) (h : ∀ w q, ¬ bad w q → O₁ w q = O₂ w q) :
    |prob (fun w => (c w).eval (O₁ w) = true) - prob (fun w => (c w).eval (O₂ w) = true)| ≤
      prob (fun w => ∃ q ∈ (c w).queries (O₁ w), bad w q) := by sorry
end CityFO
