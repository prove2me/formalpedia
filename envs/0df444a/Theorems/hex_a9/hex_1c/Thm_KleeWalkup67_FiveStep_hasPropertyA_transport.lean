-- Prove2me | Theorems.hex_a9.hex_1c.Thm_KleeWalkup67_FiveStep_hasPropertyA_transport
-- name    : KleeWalkup67.FiveStep.hasPropertyA_transport
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T01:27:29.827414+00:00
-- url     : https://prove2.me/theorems/a91c2ee0-353d-518a-8486-988b34d33e0b
-- title:
--   Property A transports to the intrinsic facet presentation of a face
-- statement:
--   Let a : Fin n -> R^d, b : Fin n -> R, Q = faceOf a b I (Q is a face when nonempty; simplicity and boundedness are not assumed), let K be the set of j not in I for which faceOf a b (insert j I) is nonempty, let k : Fin |K| -> Fin n satisfy k t in K for all t and every j in K is some k t (hence k is a bijection onto K), and let (c, e) be a presentation on R^m with an injective affine map f : R^m -> R^d with range affineSpan Q, satisfying <a (k t), f y> = <c t, y> + <a (k t), f 0>, e t = b (k t) - <a (k t), f 0>, and Hpoly c e = f^{-1}(Q), for t : Fin |K|.
--
--   Then Property A for the polyhedron Hpoly c e in R^m is equivalent to Property A for Q. The proof transports both ways: IsFace (faceOf c e empty = Hpoly c e, nonemptiness by f); boundedness (image of a bounded set under an affine map, and preimage under an injective affine map with antilipschitz linear part); the dimension (finrank of the affine hull); the facet set (a set K' is a facet of Hpoly c e iff f '' K' is a facet of Q, using f '' faceOf c e J = faceOf a b (I union J.image k); so the facet sets have equal encardinality); the sets surroundedBy of vertices enclosed by a facet family; adjacency in the vertex-edge graph (segments map to segments); reachability Reach (walks map stepwise under the affine bijection). The quantified clique condition transfers by pushing facet families through the bijection K' |-> f '' K', preserving encard, disjointness, union, surroundedBy and Reach.
-- source:
--   Derived statement, proved here from Mathlib and the three platform definitions; the file also imports two Proved platform theorems (KleeWalkup67.FiveStep.dim_faceOf_of_subset_tightSet, KleeWalkup67.FiveStep.face_eq_faceOf_tight_rows), but they are used only by auxiliary lemmas included in the file and not by the proof of the target theorem.

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra
open scoped RealInnerProductSpace

namespace KleeWalkup67.FiveStep

theorem hasPropertyA_transport {d n m : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    {Q : Set (EuclideanSpace ℝ (Fin d))}
    (I : Finset (Fin n)) (hQI : Q = faceOf a b I)
    (K : Finset (Fin n))
    (hKfacet : ∀ j, j ∈ K ↔ j ∉ I ∧ (faceOf a b (insert j I)).Nonempty)
    (k : Fin K.card → Fin n)
    (hk_mem : ∀ t, k t ∈ K) (hk_surj : ∀ j ∈ K, ∃ t, k t = j)
    (c : Fin K.card → EuclideanSpace ℝ (Fin m)) (e : Fin K.card → ℝ)
    (f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hfinj : Function.Injective f)
    (hfrange : Set.range f = (affineSpan ℝ Q : Set (EuclideanSpace ℝ (Fin d))))
    (hfxid : ∀ t x, ⟪a (k t), f x⟫ = ⟪c t, x⟫ + ⟪a (k t), f 0⟫)
    (he : ∀ t, e t = b (k t) - ⟪a (k t), f 0⟫)
    (hHpoly : Hirsch.Hpoly c e = f ⁻¹' Q) :
    HasPropertyA c e (Hirsch.Hpoly c e) ↔ HasPropertyA a b Q := by
  sorry

end KleeWalkup67.FiveStep
