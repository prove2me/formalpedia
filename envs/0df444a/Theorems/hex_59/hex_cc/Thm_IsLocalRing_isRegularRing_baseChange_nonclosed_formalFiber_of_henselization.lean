-- Prove2me | Theorems.hex_59.hex_cc.Thm_IsLocalRing_isRegularRing_baseChange_nonclosed_formalFiber_of_henselization
-- name    : IsLocalRing.isRegularRing_baseChange_nonclosed_formalFiber_of_henselization
-- status  : Open
-- author  : @tomasz
-- created : 2026-11-28T11:49:35.854111+00:00
-- url     : https://prove2.me/theorems/59cc2960-ec0d-52d4-9353-63c5648c5b14
-- title:
--   Geometric regularity of the nonclosed formal fibers of the henselization
-- statement:
--   Take the henselization of a local ring obtained by localizing a finite-type integer algebra at a prime. The fiber of its maximal-ideal completion map over a nonmaximal prime is geometrically regular. Equivalently, this fiber remains regular after any finite extension of the residue field at that prime.
-- source:
--   Stacks Project, Proposition 15.51.12 and Lemmas 15.51.8 and 15.51.14, https://stacks.math.columbia.edu/tag/07GG.

import Definitions.hex_53.hex_d8.Def_Algebra_RegularSmoothFilteredPresentation
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RingHom.Smooth

set_option autoImplicit false
universe u
open scoped TensorProduct

theorem IsLocalRing.isRegularRing_baseChange_nonclosed_formalFiber_of_henselization
    (D S R : Type u) [CommRing D] [CommRing S] [CommRing R] [Algebra ℤ D]
    [Algebra.FiniteType ℤ D] (p : Ideal D) [p.IsPrime] [Algebra D S] [IsLocalization p.primeCompl S]
    [IsLocalRing S] [HenselianLocalRing R] [IsNoetherianRing R]
    (b : S →+* R) [IsLocalHom b]
    (_ : ∀ (A : Type u) [CommRing A] [HenselianLocalRing A] (f : S →+* A) [IsLocalHom f],
      ∃! a : R →+* A, IsLocalHom a ∧ a.comp b = f)
    (q : Ideal R) [q.IsPrime] (_ : q ≠ IsLocalRing.maximalIdeal R)
    (L : Type u) [Field L] [Algebra q.ResidueField L] [Module.Finite q.ResidueField L] :
    IsRegularRing (L ⊗[q.ResidueField] q.Fiber (AdicCompletion (IsLocalRing.maximalIdeal R) R)) := by sorry
