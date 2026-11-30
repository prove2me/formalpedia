-- Prove2me | Theorems.hex_75.hex_38.Thm_RationalEllipsoid_rounded_cut_at_nearby_point
-- name    : RationalEllipsoid.rounded_cut_at_nearby_point
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-27T18:01:09.794332+00:00
-- url     : https://prove2.me/theorems/75387a36-caa7-44a2-ad4a-db459b2ca4a0
-- title:
--   A rounded ellipsoid cut through a nearby point preserves enclosure and contracts volume
-- statement:
--   For a rational ellipsoid in dimension at least two, make a cut through a point within the explicit precision distance of its center. Enlarging the shape before applying the rounded central update preserves every point of the original ellipsoid on the retained side. The square root of the determinant contracts by exp(-1/(8(n+1))), with explicit lower and upper quadratic-form bounds for the stored shape.
-- source:
--   For the bounded integer-feasibility oracle used in Koana and Kumabe, High-Multiplicity Bin Packing is FPT, Lemma 5. Builds on the rounded central ellipsoid step of EdgeSublinearMWIS.Main.rounded_ellipsoid_estimates.

import Definitions.hex_37.hex_1d.Def_EdgeSublinearMWIS_Main_RationalEllipsoids
open Matrix EdgeSublinearMWIS.Main.GLS
open Cast EllipsoidRounding EllipsoidBounds EllipsoidCenter EllipsoidPrecision EllipsoidIteration

namespace RationalEllipsoid

theorem rounded_cut_at_nearby_point (n : ℕ) (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℚ) (hA : (realShape A).PosDef)
    (a c p : Fin n→ℚ) (ha : 1 ≤ realVector a ⬝ᵥ realVector a)
    (l : ℕ) (lower : ∀ v : Fin n→ℝ,((2:ℝ)^l)⁻¹ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (realShape A *ᵥ v))
    (near : (realVector c-realVector p) ⬝ᵥ ((realShape A)⁻¹ *ᵥ (realVector c-realVector p)) ≤ (stepAccuracy n:ℝ)^2) :
    let B:=((1+stepAccuracy n)^2) • A
    let D:=gridDenominator (l+2) (2*n+4) n
    let S:=realShape (roundedStepShape n B a D (stepAccuracy n))
    let w:=realVector (roundedCenter n B a p D)
    S.PosDef ∧
      (∀ x : Fin n→ℝ,(x-realVector c) ⬝ᵥ ((realShape A)⁻¹ *ᵥ (x-realVector c)) ≤ 1 →
        realVector a ⬝ᵥ (x-realVector p) ≤ 0 → (x-w) ⬝ᵥ (S⁻¹ *ᵥ (x-w)) ≤ 1) ∧
      Real.sqrt S.det ≤ Real.exp (-1/(8*((n:ℝ)+1))) * Real.sqrt (realShape A).det ∧
      ∀ v : Fin n→ℝ,(1/4:ℝ)*(v ⬝ᵥ (realShape A *ᵥ v)) ≤ v ⬝ᵥ (S *ᵥ v) ∧
        v ⬝ᵥ (S *ᵥ v) ≤ 16*(v ⬝ᵥ (realShape A *ᵥ v)) := by sorry

end RationalEllipsoid
