-- Prove2me | Theorems.hex_66.hex_70.Thm_CatalyticLib_logBudget_facts
-- name    : CatalyticLib.logBudget_facts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-15T21:15:49.379512+00:00
-- url     : https://prove2.me/theorems/6670a589-2ac9-5bcf-b1ab-8e2537a7c2b1
-- title:
--   Arithmetic of the logarithmic budget
-- statement:
--   Write $\ell(n)=\lfloor\log_2(n+2)\rfloor+1$ for the logarithmic budget. For every $m$:
--
--   - $m+2<2^{\ell(m)}\le 2(m+2)$,
--   - $2\le \ell(m)\le m+2$,
--   - $1\le \lfloor\log_2 \ell(m)\rfloor\le \ell(m)$,
--   - $\lfloor\log_2(\ell(m)+2)\rfloor\le \lfloor\log_2 \ell(m)\rfloor+1$.
--
--   These are the inequalities a register program needs when its width is a multiple of $\ell(m)$: the input length fits in a register, and a logarithm of the budget fits in a register of the next smaller budget.
-- source:
--   Elementary register-program lemmas with no single source; stated for the register language of the platform's catalytic matching development, which compiles to the machine model of H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, Computing with a full memory: catalytic space, STOC 2014, https://doi.org/10.1145/2591796.2591874

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_5d.hex_80.Def_CatalyticLib_Macros

namespace CatalyticLib
open CatalyticMatching.General CatalyticMatching.Impl

/-- The arithmetic facts about the logarithmic budget `logBudget n = Nat.log 2 (n + 2) + 1` that register programs need. -/
theorem logBudget_facts (m : ℕ) :
    m + 2 < 2 ^ logBudget m ∧ 2 ^ logBudget m ≤ 2 * (m + 2) ∧ logBudget m ≤ m + 2 ∧
    2 ≤ logBudget m ∧ 1 ≤ Nat.log 2 (logBudget m) ∧
    Nat.log 2 (logBudget m) ≤ logBudget m ∧
    Nat.log 2 (logBudget m + 2) ≤ Nat.log 2 (logBudget m) + 1 := by sorry

end CatalyticLib
