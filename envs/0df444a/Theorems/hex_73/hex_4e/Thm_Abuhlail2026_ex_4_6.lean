-- Prove2me | Theorems.hex_73.hex_4e.Thm_Abuhlail2026_ex_4_6
-- name    : Abuhlail2026.ex_4_6
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:01:46.446646+00:00
-- url     : https://prove2.me/theorems/734ee2eb-21f0-52fb-99c1-03c75f21d914
-- title:
--   Example 4.6: the chain $0<1<b<t$
-- statement:
--   In the chain semiring $0<1<b<t$ the ideals form the chain $\{0\}\subset\{0,t\}\subset\{0,b,t\}\subset S$, the subtractive ones are $\{0\}$ and $S$, the semiring is bi-nucleus, and $\{0\}$ is strongly irreducible and k-maximal but not maximal.
-- source:
--   J. Abuhlail, On the Exchange Principle for Semirings, arXiv:2612.11527v1 (2026), Example 4.6

import Definitions.hex_93.hex_54.Def_Abuhlail2026_Defs
import Mathlib

namespace Abuhlail2026

theorem ex_4_6 :
    C4.IsCommutative ∧ C4.IsUnital ∧
      (∀ I, C4.IsIdeal I ↔ I = {0} ∨ I = {0, 3} ∨ I = {0, 2, 3} ∨ I = Set.univ) ∧
      (∀ I, C4.IsKIdeal I ↔ I = {0} ∨ I = Set.univ) ∧ C4.IsBiNucleus ∧
      C4.IsStronglyIrreducible {0} ∧ C4.IsKMaximal {0} ∧ ¬ C4.IsMaximal {0} := by sorry

end Abuhlail2026
