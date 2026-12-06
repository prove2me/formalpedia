-- Prove2me | Theorems.hex_a7.hex_c4.Thm_ssc_tour_levels
-- name    : ssc_tour_levels
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:53.890498+00:00
-- url     : https://prove2.me/theorems/a7c45e8a-4ebc-5645-8c51-a7c7e717c577
-- title:
--   Child triples are in bijection with the halves of parent triples
-- statement:
--   At two consecutive levels of the sparse Hamiltonicity encoding, suppose the children have distinct final vertices and each child endpoint pair occurs as a parent half. Since there are two children per parent, matching equal endpoint pairs gives a bijection onto all halves. The parents consequently have distinct final vertices, allowing induction up the hierarchy.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Lemma 5.5, matching adjacent tour levels, p. 14

import Definitions.hex_f0.hex_d3.Def_SscTours

theorem ssc_tour_levels {n m : ℕ} (parent : Fin m → Ssc.TourTriple (Fin n))
    (child : Fin (2*m) → Ssc.TourTriple (Fin n))
    (distinct : Function.Injective (fun i => (child i).finish))
    (appears : ∀ i, ∃ (j : Fin m) (right : Bool), (child i).ends = (parent j).half right) :
    (∃ f : Fin (2*m) ≃ Fin m × Bool, ∀ i,
      (child i).ends = (parent (f i).1).half (f i).2) ∧
      Function.Injective (fun j => (parent j).finish) := by sorry
