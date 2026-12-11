-- Prove2me | Theorems.hex_c8.hex_50.Thm_QAlgorithms_OptimalQLSPPaper_lemma_13
-- name    : QAlgorithms.OptimalQLSPPaper.lemma_13
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-10T22:47:40.415253+00:00
-- url     : https://prove2.me/theorems/c8505019-8c82-5449-bc42-24fc49d6a953
-- title:
--   Lemma 13 — exact circuit for $F_{R,D}$ and the oracle structure of $A_y$
-- statement:
--   On the promise domain, the $3R$-gate circuit satisfies $C_y|0,0\rangle=|0,F_{R,D}(y)\rangle$. For the history matrix $A_y$, each row and each column has a list of $D+1$ distinct positions covering its nonzero entries. Both location functions are chosen independently of $y$. For each entry of $A_y$, its value depends on at most one input bit, whose index is fixed by the entry positions.
--
--   **Source.** Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1, Lemma 13 and §3.4–3.5.
-- source:
--   Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1

import Mathlib
import Definitions.hex_56.hex_b7.Def_QAlgorithms_OptimalQLSPPaper_HistorySystem
import Definitions.hex_fb.hex_6a.Def_QAlgorithms_OptimalQLSPPaper_SearchParity

open scoped Matrix

namespace QAlgorithms.OptimalQLSPPaper

theorem lemma_13 (R D : ℕ) (hR : 0 < R) (hD : 2 ≤ D) (hDeven : Even D) (kappa : ℝ) :
    (∀ y ∈ frdDomain R D,
      circuitApply (frdGates y) (fun p : Fin D × Bool => if p = (⟨0, by omega⟩, false) then 1 else 0) =
        fun p => if p = (⟨0, by omega⟩, frdValue y) then 1 else 0) ∧
    (∃ ν : Fin (3 * (3 * R)) × (Fin D × Bool) → Fin (D + 1) → Fin (3 * (3 * R)) × (Fin D × Bool),
      ∀ y ∈ frdDomain R D, (∀ p, Function.Injective (ν p)) ∧
        ∀ p q, historyA (frdGates y) kappa p q ≠ 0 → ∃ l, ν p l = q) ∧
    (∃ νcol : Fin (3 * (3 * R)) × (Fin D × Bool) → Fin (D + 1) → Fin (3 * (3 * R)) × (Fin D × Bool),
      ∀ y ∈ frdDomain R D, (∀ p, Function.Injective (νcol p)) ∧
        ∀ p q, historyA (frdGates y) kappa q p ≠ 0 → ∃ l, νcol p l = q) ∧
    ∀ p q, ∃ k : Option (Fin R × Fin D), ∀ y y' : Fin R × Fin D → Bool,
      (∀ k0, k = some k0 → y k0 = y' k0) →
        historyA (frdGates y) kappa p q = historyA (frdGates y') kappa p q := by
  sorry

end QAlgorithms.OptimalQLSPPaper
