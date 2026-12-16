-- Prove2me | Theorems.hex_82.hex_7e.Thm_Sublemma_MO_mo_295285
-- name    : Sublemma.MO.mo_295285
-- status  : Open
-- author  : @1-13rm0d
-- created : 2026-12-16T19:44:16.161452+00:00
-- url     : https://prove2.me/theorems/827e3410-c9c2-562e-98c8-b2a3671edef6
-- title:
--   Orbit counts for factorizations in S₅
-- statement:
--   For the seven specified representatives in $S_5$ of types $1^5,2\,1^3,2^2\,1,3\,1^2,3\,2,4\,1,5$, count ordered factorizations $\pi=\sigma\tau$ by the number of orbits of the generated group. For one through five orbits in order, verify the rows $(24,50,35,10,1)$, $(48,52,18,2,0)$, $(80,36,4,0,0)$, $(72,42,6,0,0)$, $(108,12,0,0,0)$, $(96,24,0,0,0)$ and $(120,0,0,0,0)$.
-- source:
--   https://mathoverflow.net/questions/295285

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FinCases

set_option autoImplicit false

open Equiv

def step (a b : Perm (Fin 5)) (S : Finset (Fin 5)) : Finset (Fin 5) :=
  S ∪ S.image a ∪ S.image b

def reach (a b : Perm (Fin 5)) (i : Fin 5) : Finset (Fin 5) := (step a b)^[4] {i}

def numOrbits (a b : Perm (Fin 5)) : ℕ := (Finset.univ.image (reach a b)).card

def factCount (π : Perm (Fin 5)) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun s : Perm (Fin 5) => numOrbits s (s⁻¹ * π) = k)).card

def rep : Fin 7 → Perm (Fin 5)
  | 0 => 1
  | 1 => swap 0 1
  | 2 => swap 0 1 * swap 2 3
  | 3 => swap 0 1 * swap 1 2
  | 4 => swap 0 1 * swap 1 2 * swap 3 4
  | 5 => swap 0 1 * swap 1 2 * swap 2 3
  | 6 => swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4

def table : Fin 7 → Fin 5 → ℕ
  | 0 => ![24, 50, 35, 10, 1]
  | 1 => ![48, 52, 18, 2, 0]
  | 2 => ![80, 36, 4, 0, 0]
  | 3 => ![72, 42, 6, 0, 0]
  | 4 => ![108, 12, 0, 0, 0]
  | 5 => ![96, 24, 0, 0, 0]
  | 6 => ![120, 0, 0, 0, 0]

namespace Sublemma.MO
theorem mo_295285 : ∀ (r : Fin 7) (k : Fin 5), factCount (rep r) (k.val + 1) = table r k := by sorry
end Sublemma.MO
