-- Prove2me | Theorems.hex_7c.hex_41.Thm_Erdos1056_witness_k15
-- name    : Erdos1056.witness_k15
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:57.424891+00:00
-- url     : https://prove2.me/theorems/7c41a951-e1db-5e56-9c3a-384cf2ce0bd9
-- title:
--   Fifteen consecutive intervals with product 1 mod 34614961
-- statement:
--   Let $p = 34614961$ and let $b_0 < \dots < b_{15}$ be
--   $$45567, 291445, 1119645, 3439000, 3614661, 4448850, 5767104, 11242337, 11684542, 12800792, 18784811, 19897412, 19969552, 23762669, 33505795, 34394462.$$
--   For each of the 15 consecutive intervals $I_i = [b_i, b_{i+1})$,
--   $$\prod_{n \in I_i} n \equiv 1 \pmod p.$$
--   In the notation of the Formal Conjectures statement: `AllModProdEqualsOne 34614961 ![b_0, …, b_15]`.
--
--   _Role:_ an explicit witness for $k = 15$ in Erdős Problem 1056 (Guy A15). Here $b_i = m_i + 1$, where $m_0 < \dots < m_{15}$ are the 16 values with $m_i! \equiv 33919633 \pmod p$, so the product over $I_i$ is $m_{i+1}!/m_i! \equiv 1$. Previously recorded witnesses went up to $k = 14$ ($p = 10428007$, OEIS A060427).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.witness_k15 : Erdos1056.AllModProdEqualsOne 34614961 ![45567, 291445, 1119645, 3439000, 3614661, 4448850, 5767104, 11242337, 11684542, 12800792, 18784811, 19897412, 19969552, 23762669, 33505795, 34394462] := by sorry
