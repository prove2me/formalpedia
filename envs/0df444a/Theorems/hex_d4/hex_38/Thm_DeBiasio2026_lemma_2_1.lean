-- Prove2me | Theorems.hex_d4.hex_38.Thm_DeBiasio2026_lemma_2_1
-- name    : DeBiasio2026.lemma_2_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:02:30.182309+00:00
-- url     : https://prove2.me/theorems/d438c9f9-4b93-57e6-95d2-0697d2c09178
-- title:
--   Lemma 2.1: properties (A0), (A1), (A2) of a bipartition maximizing m e(V1, V2) - |V1| |V2|
-- statement:
--   Let k, m >= 2, |V| = k m and maximum degree at most k - 1. Let A be a nonempty proper subset of V maximizing m e(A, A^c) - |A| |A^c| among all nonempty proper subsets, and let P be A or A^c, with |P| = q m + r, 0 <= r < m. Then (A0) every vertex of P has at most q neighbours in P; (A1) if |P| >= 2 and 2 r <= m, every vertex of P has at most q - 1 neighbours in P; (A2) every independent set of vertices of P that have exactly q neighbours in P has at most r elements.
-- source:
--   L. DeBiasio, A shortcut to the Hajnal-Szemeredi theorem, arXiv:2612.15724 (2026), Lemma 2.1

import Definitions.hex_c0.hex_df.Def_DeBiasio2026_Defs
import Mathlib

namespace DeBiasio2026

open Finset

theorem lemma_2_1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m)
    (hcard : Fintype.card V = k * m) (hΔ : G.maxDegree ≤ k - 1)
    (A : Finset V) (hA : A.Nonempty) (hAc : Aᶜ.Nonempty)
    (hmax : ∀ B : Finset V, B.Nonempty → Bᶜ.Nonempty → potential G m B ≤ potential G m A)
    (P : Finset V) (hP : P = A ∨ P = Aᶜ) :
    ((∀ v ∈ P, degIn G P v ≤ P.card / m) ∧
      (2 ≤ P.card → 2 * (P.card % m) ≤ m → ∀ v ∈ P, degIn G P v + 1 ≤ P.card / m)) ∧
    ∀ U ⊆ P, G.IsIndepSet (U : Set V) → (∀ u ∈ U, degIn G P u = P.card / m) →
      U.card ≤ P.card % m := by
  sorry

end DeBiasio2026
