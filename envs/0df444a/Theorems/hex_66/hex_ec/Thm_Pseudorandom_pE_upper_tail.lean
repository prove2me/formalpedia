-- Prove2me | Theorems.hex_66.hex_ec.Thm_Pseudorandom_pE_upper_tail
-- name    : Pseudorandom.pE_upper_tail
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T12:47:58.559804+00:00
-- url     : https://prove2.me/theorems/66ec6661-680c-41d2-bf0a-a1bb5626bcbc
-- title:
--   Pseudorandom: p E upper tail
-- statement:
--   **Bernstein-type bounded differences, upper tail**, on a product space over any
--   finite index type.
--
--   Source: https://github.com/jtraverso/gjkkl-matching-count/blob/2d51367b7777a669de247e10b5e93229c8e06f1c/RequestProject/Pseudorandom/Bernstein.lean#L373-L393
-- source:
--   https://github.com/jtraverso/gjkkl-matching-count/blob/2d51367b7777a669de247e10b5e93229c8e06f1c/RequestProject/Pseudorandom/Bernstein.lean#L373-L393

module
public import Definitions.hex_5a.hex_5a.Def_RequestProject_Pseudorandom_FiniteProb
public import Definitions.hex_ed.hex_ed.Def_RequestProject_Pseudorandom_Bernstein
set_option autoImplicit true
@[expose] public section
public section
open Pseudorandom
open Finset
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

theorem Pseudorandom.pE_upper_tail (P : ι → α → ℝ) (hP : IsPMF P)
    (f : (ι → α) → ℝ) (c q : ι → ℝ) (R : ι → Finset α) (L : ℝ) (hL : 0 < L)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ L) (hf : CoordGap f c) (hfR : CoordRare f R)
    (hq : ∀ i, ∑ a ∈ R i, P i a ≤ q i) (t : ℝ) (ht : 0 < t) :
    pProb P (fun ω => t ≤ f ω - pE P f) ≤
      Real.exp (-(t ^ 2 / (2 * ((∑ i, q i * c i ^ 2) + L * t)))) := by sorry
