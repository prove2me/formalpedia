-- Prove2me | Theorems.hex_b7.hex_69.Thm_MarkovScattering_WordGeometry_affine_section
-- name    : MarkovScattering.WordGeometry.affine_section
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:47:58.970845+00:00
-- url     : https://prove2.me/theorems/b7695e4d-e952-56a6-89f3-ea30a518e34e
-- title:
--   The ABHY region is an affine section of stochastic matrices
-- statement:
--   On the fixed positive interval-weight slice, intersecting the affine image with all stochastic matrices gives exactly the image of the region cut out by the planar inequalities. Row sums are one throughout. Erasure probabilities detect all proper slack inequalities.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/WordAffineSlice.lean#L94

import Definitions.hex_d5.hex_11.Def_MarkovScattering_AffineWordKernel
open scoped BigOperators
open MarkovScattering MarkovScattering.WordGeometry MarkovScattering.WordChain

theorem MarkovScattering.WordGeometry.affine_section {m : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (c : Finset (Fin m) → K) (hm : 2 ≤ m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) :
    ((slice c).map (affineKernel c) : Set (State m → State m → K)) ∩ stochasticRegion m =
      affineKernel c '' {y | y ∈ slice c ∧ InRegion c y} := by sorry
