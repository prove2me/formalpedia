-- Prove2me | Theorems.hex_cd.hex_87.Thm_IPPComplexities_Unconditional_Diag_imp_to_w
-- name    : IPPComplexities.Unconditional.Diag.imp_to_w
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:47:06.596081+00:00
-- url     : https://prove2.me/theorems/cd870810-8973-5108-b75a-7bd099d39457
-- title:
--   LOOP programs compile to counter programs with linear overhead
-- statement:
--   Let $p$ be a *LOOP program* (definition `IPPComplexities_Unconditional_DiagLang`): instructions $x:=0$, $x:=x+1$, $x:=x-1$, $x:=y$, *read* (store the input length in $x$ and the binary value of the input in $y$), sequencing, *repeat $c_x$ times*, and *if $c_x\neq 0$*. Write $\mathrm{exec}(p)$ for its semantics and $\mathrm{cost}(p)$ for its cost (which charges every register copy and loop by the values involved, and the read instruction by $(|w|+1)2^{|w|+1}$).
--
--   Then there are a counter program $q$ and a constant $C$ such that for every input $w\in\{0,1\}^*$, running $q$ from all-zero registers on $w$ terminates after some $t$ steps with final registers $c$ satisfying
--
--   $$
--   c_0=\bigl(\mathrm{exec}(p)(0,w)\bigr)_0 \qquad\text{and}\qquad t\le C\,\bigl(\mathrm{cost}(p)(0,w)+1\bigr).
--   $$
--
--   This is a compilation lemma that allows the decision procedure of Theorem 1.1 to be written in a convenient structured language.
-- source:
--   Amit–Goldreich, On the Complexities of Interactive Proofs of Proximity, STOC 2027 submission #297, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/297.pdf, proof of Theorem 1.1 (pp. 8–9)

import Definitions.hex_58.hex_da.Def_IPPComplexities_Unconditional_DiagLang
import Definitions.hex_21.hex_fc.Def_IPPComplexities_Unconditional_DiagCode

namespace IPPComplexities.Unconditional.Diag

/-- LOOP programs compile to counter programs with linear overhead in the cost model. -/
theorem imp_to_w (p : IProg) : ∃ (q : WProg) (C : ℕ), ∀ w : List Bool,
    ∃ (c : ℕ → ℕ) (i : List Bool) (t : ℕ), WEval q (fun _ => 0) w c i t ∧
      c 0 = (p.exec ((fun _ => 0), w)).1 0 ∧ t ≤ C * (p.cost ((fun _ => 0), w) + 1) := by sorry

end IPPComplexities.Unconditional.Diag
