-- Prove2me | Theorems.hex_66.hex_76.Thm_ExPostPrivacy_anytime
-- name    : ExPostPrivacy.anytime
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:08:11.304785+00:00
-- url     : https://prove2.me/theorems/6676ffb2-5338-5531-be85-51d99c639072
-- title:
--   Theorem 5 — Uniform Brownian composition with drift restored
-- statement:
--   Every finite prefix has mutually absolutely continuous laws for neighboring inputs. In either direction, the chance of crossing $V/2+\sqrt{(V+\gamma)\log((V+\gamma)/(\gamma\beta^2))}$ at any nonempty prefix is at most $\beta$, where $V$ sums reciprocal realized variances.
-- source:
--   Rogers et al. https://arxiv.org/pdf/2306.13824 Theorem 5, pp. 11–12, corrected finite-prefix target with drift from Theorem 4

import Definitions.hex_e9.hex_87.Def_ExPostPrivacy_Filters

open MeasureTheory ProbabilityTheory PrivInfoHier.Main
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem anytime {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y] (adj : X → X → Prop)
    (P : Process X R Y) (A : RequestStrategy R Y) (c : Charge R Y)
    (γ β : ℝ) (hg : 0 < γ) (hb : 0 < β) (hb' : β < 1)
    (hs : ∀ x x', adj x x' → ∀ n h, ∃ u, BNR ((P.rule n h).law x)
      ((P.rule n h).law x') (c.val n h) u) :
    ∀ x x', adj x x' →
      (∀ m, front P A m x ≪ front P A m x' ∧ front P A m x' ≪ front P A m x) ∧
      interLaw P A x (crossing P A x x' c γ β) ≤ ENNReal.ofReal β ∧
      interLaw P A x' (crossing P A x' x c γ β) ≤ ENNReal.ofReal β := by sorry

end ExPostPrivacy
