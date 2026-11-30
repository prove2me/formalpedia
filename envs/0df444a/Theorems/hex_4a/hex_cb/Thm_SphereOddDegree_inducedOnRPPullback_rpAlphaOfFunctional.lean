-- Prove2me | Theorems.hex_4a.hex_cb.Thm_SphereOddDegree_inducedOnRPPullback_rpAlphaOfFunctional
-- name    : SphereOddDegree.inducedOnRPPullback_rpAlphaOfFunctional
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:04:18.625249+00:00
-- url     : https://prove2.me/theorems/4acba093-67df-53ae-b27d-2f3eaed2459d
-- title:
--   Sphere Odd Degree: induced On RPPullback rp Alpha Of Functional
-- statement:
--   **Conditional naturality.** If a functional `g : H₁(RPⁿ; F₂) → F₂` is
--   invariant under the homology pushforward of a descended odd map
--   `fbar = inducedOnRP f hf` (i.e. `g ∘ fbar_* = g`), then the pullback of the
--   descended odd map fixes the corresponding cohomology class:
--   `fbar^*(rpAlphaOfFunctional n g) = rpAlphaOfFunctional n g`.
--
--   The proof uses the universal coefficient theorem over `F₂` in full: naturality
--   (`kroneckerMap_naturality_apply`) transports the invariance of `g` to an equality
--   of Kronecker functionals, and injectivity (`kroneckerMap_injective`) lifts it back
--   to an equality of cohomology classes.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ConstructRPAlpha.lean#L45-L56
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ConstructRPAlpha.lean#L45-L56

import Definitions.hex_e4.hex_80.Def_NRR_OddSphereDegree_AlgebraicTopology_KroneckerNaturality
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_e9.hex_8d.Def_NRR_OddSphereDegree_MonodromyCharacter
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.inducedOnRPPullback_rpAlphaOfFunctional (n : ℕ)
    (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (g : homologyZMod2 (TopCat.of (RP n)) 1 →ₗ[ZMod 2] ZMod 2)
    (hg : g.comp (homologyPushZMod2 (TopCat.ofHom (inducedOnRP f hf)) 1).hom = g) :
    (inducedOnRPPullback f hf 1).hom (rpAlphaOfFunctional n g)
      = rpAlphaOfFunctional n g := by sorry
