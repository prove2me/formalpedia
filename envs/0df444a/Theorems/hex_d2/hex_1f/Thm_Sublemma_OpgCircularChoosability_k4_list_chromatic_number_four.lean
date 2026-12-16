-- Prove2me | Theorems.hex_d2.hex_1f.Thm_Sublemma_OpgCircularChoosability_k4_list_chromatic_number_four
-- name    : Sublemma.OpgCircularChoosability.k4_list_chromatic_number_four
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T05:27:02.468047+00:00
-- url     : https://prove2.me/theorems/d21fe8d0-228d-5153-8322-06fe2409fc12
-- title:
--   List chromatic number of K4 is four
-- statement:
--   The list chromatic number of the complete graph $K_4$ is $4$:
--
--   $$\chi_{\ell}(K_4) = 4.$$
--
--   Specifically, for any palette size $p$ and any assignment $L : \text{Fin}\, 4 \to \mathcal{P}(\text{Fin}\, p)$ of lists of size at least $4$ to the vertices of $K_4$, there exists a proper (injective) list colouring $c(v) \in L(v)$, whereas no injective colouring of $4$ vertices with $3$ colours exists.
-- source:
--   https://www.openproblemgarden.org/op/circular_choosability_of_planar_graphs (q = 1 case; https://github.com/1-13rm0d/sublemma/tree/main/proofs/opg-circular-choosability-of-planar-graphs)

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation

namespace Sublemma.OpgCircularChoosability
theorem k4_list_chromatic_number_four :
    (∀ (p : ℕ) (L : Fin 4 → Finset (Fin p)), (∀ v, 4 ≤ (L v).card) →
      ∃ c : Fin 4 → Fin p, (∀ v, c v ∈ L v) ∧ Function.Injective c) ∧
    ¬ ∃ c : Fin 4 → Fin 3, Function.Injective c := by sorry
end Sublemma.OpgCircularChoosability
