-- Prove2me | Theorems.hex_4c.hex_88.Thm_ExPostPrivacy_separate_filter_front
-- name    : ExPostPrivacy.separate_filter_front
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:31:08.946819+00:00
-- url     : https://prove2.me/theorems/4c881c74-eabf-520d-b137-78fa47d113ff
-- title:
--   Composition of two privacy filters through a fixed horizon
-- statement:
--   For a fixed horizon $m$, require the pairwise conditional good-law or ex-post certificate alternatives only at each admitted index $n<m$. Then the first $m$ masked requests and responses are $(\varepsilon+E,\delta+D+\beta)$-DP. The hypotheses impose no condition on the mechanisms after this horizon.
-- source:
--   Rogers et al. https://arxiv.org/pdf/2306.13824 Theorem 3. Supporting result for the textbook formulation.

import Definitions.hex_e9.hex_87.Def_ExPostPrivacy_Filters

open PrivInfoHier.Main MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ExPostPrivacy

theorem separate_filter_front {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y] (adj : X → X → Prop)
    (P : Process X R Y) (A : RequestStrategy R Y) (c : Charge R Y)
    (r d b : Rate R Y) (ε δ E D β : ℝ)
    (he : 0 < ε) (hd : 0 ≤ δ) (hE : 0 < E) (hD : 0 ≤ D) (hb : 0 < β) (hb' : β < 1)
    (m : ℕ) (hs : ∀ x x', adj x x' → ∃ H : Process X R Y, ∀ n < m, ∀ w,
      allowed (separate c r d b ε δ E D β) n w →
        let h := context n w
        let M := (P.rule n h).law
        let L := (H.rule n h).law
        (Good (M x) (M x') (L x) (L x') (r.val n h) (d.val n h) ∧
          b.val n h = 0 ∧ ∀ y, c.val n h y = 0) ∨
        (r.val n h = 0 ∧ d.val n h = 0 ∧ L x = M x ∧ L x' = M x' ∧
          Certified (fun i j => (i = x ∧ j = x') ∨ (i = x' ∧ j = x)) M (c.val n h) (b.val n h) ∧
          ∀ y, paid c n w + c.val n h y ≤ E)) :
    ContinualCounting.IsApproxDP adj (fun x => (output P A (separate c r d b ε δ E D β) x).map
        (fun w (i : Fin m) => w i.val))
      (ε + E) (δ + D + β) := by sorry

end ExPostPrivacy
