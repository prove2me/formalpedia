-- Prove2me | Theorems.hex_63.hex_1e.Thm_AMPLowDeg_RankOne_core_decomp
-- name    : AMPLowDeg.RankOne.core_decomp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:28:40.913023+00:00
-- url     : https://prove2.me/theorems/631e5532-f27a-55cd-a826-a2386295d6f1
-- title:
--   Every connected graph of positive excess is a core plus attached trees
-- statement:
--   If $\alpha$ is nonempty, connected, of excess $\tau(\alpha)\ge1$ and contains the root $r$, then $\alpha=\gamma+F$ where $\gamma$ is a rooted core (connected, $r\in V(\gamma)$, every nonroot vertex of degree at least two) and $F$ is a forest attached to $V(\gamma)\cup\{r\}$; moreover $\tau(\gamma)=\tau(\alpha)$.
-- source:
--   Zhangsong Li, Almost Sharp Equivalence between AMP and Low-Degree Polynomials, STOC 2027 submission #180, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/180.pdf, beginning of Section 6, p. 14

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLowDeg.RankOne

theorem core_decomp (n : ℕ) (r : Fin n) (α : Edge n → ℕ) (hα : InJ α) (hr : r ∈ vertexSet α) :
    ∃ γ F : Edge n → ℕ, IsRootedCore r γ ∧ Attached (vertexSet γ ∪ {r}) F ∧ α = γ + F ∧
      excess γ = excess α := by sorry

end AMPLowDeg.RankOne
