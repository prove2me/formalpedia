-- Prove2me | Theorems.hex_59.hex_53.Thm_SensitivityTrial_same_witness
-- name    : SensitivityTrial.same_witness
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T09:28:38.034409+00:00
-- url     : https://prove2.me/theorems/5953a8c9-b4cf-4f9c-a585-1ae22560f9ba
-- title:
--   A sufficiently precise even-radius certificate supplies a strict 2.15 witness at every precision
-- statement:
--   Let $C$ be a sensitivity-profile certificate with even radius $R>1$, vertex count $v$, and period $p$. Put $V=v^p$. Suppose that for natural numbers $k,u$,
--
--   $$
--   R^{43k+42}\leq V^{20(k+1)},\qquad uV^{20}\leq k+1,\qquad R<2^u.
--   $$
--
--   Then there is a strict certificate for $R^{43}<V^{20}$, and the same input certificate satisfies $R^{43j+42}\leq V^{20(j+1)}$ for every natural $j$. The result transfers one sufficient-precision even-radius certificate to the cofinal witness family.
-- source:
--   Prove2Me sensitivity parity trial using the public sensitivity-profile certificate and finite-precision predecessor https://prove2.me/theorems/f6083780-4473-4a57-b3f6-8d78b8ed4506.

import Definitions.hex_6f.hex_70.Def_SensitivityProfileCycle
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open SensitivityProfileCycle
open scoped BigOperators Classical

theorem SensitivityTrial.same_witness (C : Certificate) (k u : ℕ) (hr : 1 < C.radius)
    (hc : C.radius^(43*k+42) ≤ (C.vertices^C.period)^(20*(k+1)))
    (hu : u * (C.vertices^C.period)^20 ≤ k+1) (hR : C.radius < 2^u) (he : Even C.radius) :
    (∃ c : Certificate, 1 < c.radius ∧ c.radius^43 < (c.vertices^c.period)^20) ∧
      ∀ j : ℕ, C.radius^(43*j+42) ≤ (C.vertices^C.period)^(20*(j+1)) := by sorry
