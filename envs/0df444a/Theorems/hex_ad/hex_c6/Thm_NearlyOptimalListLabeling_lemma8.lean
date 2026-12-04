-- Prove2me | Theorems.hex_ad.hex_c6.Thm_NearlyOptimalListLabeling_lemma8
-- name    : NearlyOptimalListLabeling.lemma8
-- status  : Open
-- author  : @ajhconway
-- created : 2026-12-03T21:59:51.075659+00:00
-- url     : https://prove2.me/theorems/adc6e4bc-a576-5abe-9478-ae671bd2d9ed
-- title:
--   Lemma 8 — comparing path increments with free-slot density
-- statement:
--   For an insertion that goes from a branch $p$ to a child $q$, let $F_p,F_q$ be the free fractions at the ends of the respective lifetimes. If the initial key split and the child capacity are exact, then $F_q-F_p\ge\Delta_p(v)$. In the rounded execution,
--   $$
--   F_q-F_p\ge\Delta_p(v)-8/m_p.
--   $$
--
--   The additional term is an explicit proof obligation for integer placement. The experiment still uses the source increment based on the ideal array skew.
--
--   **Formalization note.** The displayed inequality in the paper uses a balanced item split and ideal child sizes. In the integer execution the $8/m_p$ allowance is an additional obligation. The exact clause requires an even initial item count at the parent and equality of the actual child capacity with the ideal size for its routing side.
-- source:
--   Bender et al., Nearly Optimal List Labeling, arXiv:2405.00807v1, §5.2, pp. 10–11. https://arxiv.org/pdf/2405.00807v1#page=11

import Definitions.hex_d8.hex_c8.Def_NearlyOptimalListLabeling_History

namespace NearlyOptimalListLabeling

theorem lemma8 (a b : ℝ) (hb : 0 < b) (hab : 100 * b ≤ a) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      let p : Tuning := ⟨m / 2, a, b⟩
      ∀ (leaf : LeafRule) (initial inserts : List ℕ)
        (hinput : Execution.AdmissibleInput m initial inserts) (hne : 0 < inserts.length),
      ∀ sample ∈ (PathSample.law p leaf m initial inserts hne).support,
      ∀ (i : ℕ) (parent child : Episode),
        sample.episodeAt i = some parent → sample.episodeAt (i + 1) = some child →
        let change := child.segment.finalFree - parent.segment.finalFree
        sample.driftAt p i - 8 / parent.segment.capacity ≤ change ∧
        (∀ (k : ℕ) (pivot : Option ℕ) (event : InsertionEvent)
            (hkind : parent.kind = .branch k pivot) (hevent : sample.event = some event),
          let E := parent.segment.experiment p pivot
          let j := PathSample.localIndex parent.segment event.key / E.width k
          Even parent.segment.initial.length →
          (child.segment.capacity : ℝ) = (parent.segment.capacity : ℝ) / 2 +
              WindowExperiment.sign (goesRight pivot event.key) * E.arraySkew k j →
          sample.driftAt p i ≤ change) := by sorry

end NearlyOptimalListLabeling
