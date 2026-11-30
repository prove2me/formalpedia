-- Prove2me | Theorems.hex_6a.hex_3d.Thm_Erdos274_mass_biUnion_le_sum_mass_fiber
-- name    : Erdos274.mass_biUnion_le_sum_mass_fiber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:00:42.493495+00:00
-- url     : https://prove2.me/theorems/6a3dfb39-66e2-4ed2-9bf7-ff8870685fe7
-- title:
--   Erdos274: mass bi Union le sum mass fiber
-- statement:
--   **The fiber assembly inequality**, an abstraction of the divisor-mass
--   manipulation in the inductive step of Sun's proof of his Theorem 3.1 (Sun
--   2004; cf. Berger–Felzenbaum–Fraenkel 1987, Lemma IV, which Sun's Remark 3.2
--   identifies with the pyramidal, `H = {e}` case of that theorem):
--   sizes `W j` are distributed over `p` fibers; a crossing index
--   (`j ∈ cross`) has `W j = p * w j` and appears in every fiber, any other index
--   has `W j = w j` and appears in at least one fiber.  Then the divisor mass of
--   the `W j` is at most the sum over fibers of the divisor masses of the local
--   `w j` families.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/DivisorMass.lean#L249-L329
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/DivisorMass.lean#L249-L329

module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Star.Basic
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset

theorem Erdos274.mass_biUnion_le_sum_mass_fiber {κ γ : Type*} [Fintype κ] [Fintype γ]
    {p : ℕ} (hp : p ≠ 0) (hγ : Fintype.card γ = p)
    (w W : κ → ℕ) (hw0 : ∀ j, w j ≠ 0)
    (J : γ → Finset κ) (cross : Finset κ)
    (hcrossW : ∀ j ∈ cross, W j = p * w j)
    (hlocalW : ∀ j ∉ cross, W j = w j)
    (hcrossJ : ∀ j ∈ cross, ∀ c, j ∈ J c)
    (hallJ : ∀ j : κ, ∃ c, j ∈ J c) :
    mass (Finset.univ.biUnion fun j ↦ (W j).divisors) ≤
      ∑ c : γ, mass ((J c).biUnion fun j ↦ (w j).divisors) := by sorry
