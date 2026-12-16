-- Prove2me | Theorems.hex_74.hex_ec.Thm_OAI_NumberTheory_ABC_Effective_primrec_maximizers
-- name    : OAI.NumberTheory.ABC.Effective.primrec_maximizers
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T15:02:42.185384+00:00
-- url     : https://prove2.me/theorems/74ec41ef-dc40-5698-9363-a7392ef1f390
-- title:
--   §13.2 (the least multiplier) — the Lean's cutoff and all maximizing triples are primitive recursive in p/q
-- statement:
--   OpenAI, p. 60: “For $\varepsilon = u/v$ with $u, v$ positive integers, $B_\varepsilon$ is computable by integer arithmetic. Factor each product $abc$ and compare the rational numbers $c^v/\mathrm{rad}(abc)^{u+v}$ by cross multiplication.” And, on p. 1: “For rational $\varepsilon > 0$ the least possible $K_\varepsilon$ is computable.”
--
--   The statement: there are functions `limit : ℕ → ℕ → ℕ` and `best : ℕ → ℕ → List RawTriple`, both `Primrec₂` (primitive recursive in Mathlib's sense), such that for all positive natural numbers $p, q$, writing $\delta = p/q$: `limit p q` $=$ `cutoff δ`, the list `best p q` is nonempty, and a triple $t$ is in `best p q` if and only if it is admissible and `ratio δ t` $=$ `optimum δ`. It is OpenAI's comparator statement `primrec_maximizers`, unchanged apart from its docstring.
--
--   *Formalization note.* The paper's cutoff $B_\varepsilon$ does not occur in the Lean: the Lean's `cutoff δ` is a different function, and the statement does not relate the two. The statement asserts outright that the list `best p q` is nonempty (that a maximum is attained), where `optimum δ` is the supremum over the triples with $c <$ `cutoff δ` only, while the membership clause for `best` has no bound on $c$. The paper says the search is computable; the Lean asserts primitive recursiveness (`Primrec₂`), uniformly in $p$ and $q$, for the Lean's `cutoff δ` and for the list of all admissible triples attaining the maximum, which the paper does not state.
-- source:
--   OpenAI, The abc conjecture, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf, p. 60, §13.2 (the least multiplier); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/EffectiveABC.lean (result family 383), Apache License 2.0

import Mathlib.Computability.Primrec.List
import Definitions.hex_3d.hex_0e.Def_ABCEffective

namespace OAI.NumberTheory.ABC.Effective

theorem primrec_maximizers :
    ∃ (limit : ℕ → ℕ → ℕ) (best : ℕ → ℕ → List RawTriple),
      Primrec₂ limit ∧ Primrec₂ best ∧ ∀ p q : ℕ, 0 < p → 0 < q →
        let δ := (p : ℝ) / q
        limit p q = cutoff δ ∧ best p q ≠ [] ∧
        ∀ t, t ∈ best p q ↔ Admissible t ∧ ratio δ t = optimum δ := by
  sorry

end OAI.NumberTheory.ABC.Effective
