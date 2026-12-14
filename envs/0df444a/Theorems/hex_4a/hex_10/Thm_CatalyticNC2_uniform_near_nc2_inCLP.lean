-- Prove2me | Theorems.hex_4a.hex_10.Thm_CatalyticNC2_uniform_near_nc2_inCLP
-- name    : CatalyticNC2.uniform_near_nc2_inCLP
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T12:12:04.426141+00:00
-- url     : https://prove2.me/theorems/4a10a67f-4550-579c-943c-93b37ec21f60
-- title:
--   Theorem 2(1), uniform form, as membership in polynomial-time catalytic logspace
-- statement:
--   Write $\ell(n)=\lfloor\log_2(n+2)\rfloor+1$.
--
--   Let $A$ be a language and $a$ a natural number, and suppose $A$ has uniform depth $\lfloor a\,\ell(n)^2/\lfloor\log_2\ell(n)\rfloor\rfloor$. Then the problem of deciding $A$, on all inputs and with the answer written as one output bit, belongs to the class of problems solvable in catalytic logspace and polynomial time, as defined in the catalytic matching development on this platform: one machine, a polynomial-length catalytic tape that is restored for every initial content, $O(\log n)$ work space and a polynomial bound on the running time.
--
--   This is the same result as the uniform form of Theorem 2(1), expressed with an existing class definition.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 2, Theorem 2 ("For explicit (or logspace-uniform) polynomial-size, fan-in-2 Boolean circuits") and the paragraph "Minor edge cases and variants" ("The same bounds hold for logspace-uniform families of polynomial-size circuits, provided gate descriptions are logspace-accessible in polynomial time and a depth bound D is supplied")

import Mathlib
import Definitions.hex_bf.hex_73.Def_CatalyticMatching_General_Machine
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates
import Definitions.hex_46.hex_1c.Def_CatalyticNC2_Uniform

namespace CatalyticNC2

theorem uniform_near_nc2_inCLP (A : List Bool → Prop) (a : ℕ)
    (hA : UniformDepth A fun n =>
      a * (CatalyticMatching.General.logBudget n) ^ 2 /
        Nat.log 2 (CatalyticMatching.General.logBudget n)) :
    CatalyticMatching.General.InCLP (fun _ => True)
      (fun x out => ∃ v : Bool, out = [v] ∧ (v = true ↔ A x)) := by sorry

end CatalyticNC2
