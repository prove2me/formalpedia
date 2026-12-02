-- Prove2me | Theorems.hex_63.hex_66.Thm_LaverTable_FiniteTable_q4_at_nine
-- name    : LaverTable.FiniteTable.q4_at_nine
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-02T09:26:15.761697+00:00
-- url     : https://prove2.me/theorems/63666503-6fff-5b29-b3c1-5ab907e83f86
-- title:
--   The known threshold $q(4)=9$
-- statement:
--   The least stage at which the first row of a Laver table has period at least $16$ is $n=9$.
--
--   In symbols, there is a binary family $F$ with $Q_4(F,9)$: the first-row period of $F_9$ is at least $16$, and for every $k<9$ the first-row period of $F_k$ is less than $16$. This is the finite computation recorded as OEIS A098820; $A_9$ has $512$ entries per row.
--
--   **Formalization Note.** No relation between the tables $F_k$ for different $k$ is assumed, and the statement is existential in the family.
-- source:
--   OEIS A098820, https://oeis.org/A098820 (values of the first-row period)

import Definitions.hex_16.hex_57.Def_LaverTable_Period
set_option autoImplicit false

namespace LaverTable.FiniteTable

theorem q4_at_nine : ∃ family : BinaryFamily, Q4At family 9 := by
  sorry

end LaverTable.FiniteTable
