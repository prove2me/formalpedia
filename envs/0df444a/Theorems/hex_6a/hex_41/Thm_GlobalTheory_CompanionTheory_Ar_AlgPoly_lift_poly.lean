-- Prove2me | Theorems.hex_6a.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_AlgPoly_lift_poly
-- name    : GlobalTheory.CompanionTheory.Ar.AlgPoly.lift_poly
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:30:32.65915+00:00
-- url     : https://prove2.me/theorems/6a4173fe-dcb7-524b-a9f0-a7376550411c
-- title:
--   Alg Poly: lift poly
-- statement:
--   The Alg Poly construction uses the lift poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AlgebraicElementHomogRelation.lean#L113-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AlgebraicElementHomogRelation.lean#L113-L131

import Mathlib
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_16.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicElementHomogRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.AlgPoly
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.AlgPoly.lift_poly {y : (Σ k, ι k) → Ω} {b : K → ℕ} {H : MRing ι} (P : Polynomial Ω)
    (hP : ∀ j, j ∈ P.support → ∃ g : MRing ι, IsMultiHomog g b ∧ aeval y g = P.coeff j * aeval y H) :
    ∃ L : Polynomial (MRing ι), (∀ j, IsMultiHomog (L.coeff j) b) ∧
      L.map (aeval y : MRing ι →ₐ[ℤ] Ω).toRingHom = Polynomial.C (aeval y H) * P := by sorry
