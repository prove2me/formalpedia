-- Prove2me | Theorems.hex_c7.hex_15.Thm_QAlgorithms_OptimalQLSPPaper_lemma_12
-- name    : QAlgorithms.OptimalQLSPPaper.lemma_12
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-10T22:47:27.494982+00:00
-- url     : https://prove2.me/theorems/c7158a29-ab80-543a-9278-f6ef66c4ad67
-- title:
--   Lemma 12 — small-advantage lower bound for $F_{R,D}$ (cited)
-- statement:
--   For every $0<c<1/2$ there is $C>0$ such that every $T$-query algorithm computing $F_{R,D}$ on its promise domain with error at most $1/2-c^R$ has $T\ge CR\sqrt D$ (for even $D\ge2$, $R\ge1$).
--
--   **Source.** Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1, Lemma 12, §3.3 (BBBV97 + Lee–Roland XOR lemma).
--
--   **Differences from the source.** Stated only for $\mathrm{XOR}_R\circ\mathrm{LR}_D$, not the general XOR lemma. Uses the shared `QueryAlg` model (standard XOR queries).
-- source:
--   Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1

import Mathlib
import Definitions.hex_f6.hex_18.Def_QAlgorithms_Defs_Query
import Definitions.hex_fb.hex_6a.Def_QAlgorithms_OptimalQLSPPaper_SearchParity

open scoped Matrix

namespace QAlgorithms.OptimalQLSPPaper

theorem lemma_12 (c : ℝ) (hc0 : 0 < c) (hc : c < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R D : ℕ), 0 < R → 2 ≤ D → Even D →
      ∀ (W : Type) [Fintype W] [DecidableEq W] (T : ℕ)
        (A : QueryAlg (Fin R × Fin D) Bool W T) (out : ((Fin R × Fin D) × Bool) × W → Bool),
        A.ComputesWithError out (frdDomain R D) frdValue (1 / 2 - c ^ R) →
          C * R * Real.sqrt D ≤ T := by
  sorry

end QAlgorithms.OptimalQLSPPaper
