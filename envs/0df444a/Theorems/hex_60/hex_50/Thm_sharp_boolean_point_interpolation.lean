-- Prove2me | Theorems.hex_60.hex_50.Thm_sharp_boolean_point_interpolation
-- name    : sharp_boolean_point_interpolation
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:21:49.819909+00:00
-- url     : https://prove2.me/theorems/6050b345-4cef-5deb-976f-02fcf2cc67b1
-- title:
--   Sharp degree and sparse basis for interpolation on a Boolean point set
-- statement:
--   Over every field, all labelings of N prescribed Boolean points can be interpolated using the same basis of at most N square-free monomials of degree at most floor(log₂ N). For each N≥2 some N-point set and binary singleton label require precisely that degree.
-- source:
--   Formalized research result, inventory entry P06-10.

import Definitions.hex_53.hex_4b.Def_B66P0610
open BooleanPointInterpolation

theorem sharp_boolean_point_interpolation {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] (S : Finset (Finset ι)) : (∃ B : Finset (S → K), B.card≤S.card ∧ (∀ v∈B, v∈BooleanPointInterpolation.rows K S S.card.log2) ∧ Submodule.span K (B : Set (S → K))=⊤) ∧ (∀ d (w : S → K), (∃ x,w x≠0) → (∀ T : Finset ι, T.card≤d → ∑ x : S,w x*BooleanPointInterpolation.mon T x.1=0) → 2^(d+1)≤S.card) ∧ (∀ d (B : Finset (S → K)), (∀ v∈B,v∈BooleanPointInterpolation.rows K S d) → Submodule.span K (B : Set (S → K))=Submodule.span K (BooleanPointInterpolation.rows K S d) → (BooleanPointInterpolation.nextRows B).card≤(Fintype.card ι+1)*B.card ∧ ∃ C⊆BooleanPointInterpolation.nextRows B, C.card≤S.card ∧ (∀ v∈C,v∈BooleanPointInterpolation.rows K S (d+1)) ∧ Submodule.span K (C : Set (S → K))=Submodule.span K (BooleanPointInterpolation.rows K S (d+1))) ∧ (∀ (N : ℕ), 2≤N → ∃ (U : Finset (Finset ℕ)) (t : Finset ℕ), U.card=N ∧ t∈U ∧ ∀ d<N.log2, ¬∃ p∈BooleanPointInterpolation.polys ℕ K d, ∀ x∈U, p x=if x=t then 1 else 0) := by sorry
