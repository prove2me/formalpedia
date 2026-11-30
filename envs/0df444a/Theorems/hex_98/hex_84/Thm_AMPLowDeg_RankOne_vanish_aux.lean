-- Prove2me | Theorems.hex_98.hex_84.Thm_AMPLowDeg_RankOne_vanish_aux
-- name    : AMPLowDeg.RankOne.vanish_aux
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:28:35.22503+00:00
-- url     : https://prove2.me/theorems/9884c5bf-5cf5-5578-bacb-4bc11f52b2e7
-- title:
--   Disconnected or rootless graphs do not contribute (general root)
-- statement:
--   For the auxiliary channel at $s>0$: if $|\alpha|\ge1$ and either the root $r\notin V(\alpha)$ or $\alpha$ is disconnected, then $A_\alpha(\theta)=0$ almost surely. This is Lemma 2.5(1).
--
--   **Formalization Note** The root vertex (the paper's vertex $1$) is an arbitrary `r : Fin n`; the auxiliary channel is `R = \sqrt s\,\theta+Z` at an arbitrary strength $s>0$ (the paper takes $s=q_{\mathrm{AMP}}$).
-- source:
--   Zhangsong Li, Almost Sharp Equivalence between AMP and Low-Degree Polynomials, STOC 2027 submission #180, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/180.pdf, Lemma 2.5(1), p. 8; Section 5, p. 14

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLowDeg.RankOne

theorem vanish_aux (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π)
    (n : ℕ) (r : Fin n) (s : ℝ) (hs : 0 < s) (α : Edge n → ℕ) (h1 : 1 ≤ absIdx α)
    (h : r ∉ vertexSet α ∨ ¬ IsConnected α) :
    Aaux π s r α =ᵐ[chanLaw π n] 0 := by sorry

end AMPLowDeg.RankOne
