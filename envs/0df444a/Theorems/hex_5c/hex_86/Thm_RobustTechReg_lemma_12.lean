-- Prove2me | Theorems.hex_5c.hex_86.Thm_RobustTechReg_lemma_12
-- name    : RobustTechReg.lemma_12
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:12.265778+00:00
-- url     : https://prove2.me/theorems/5c863571-9489-58f0-b8b2-4cb95aaa8568
-- title:
--   Lemma 12 — under $\hat f_{l_0}$, [OC-C] is tight for $s\ge l_0$
-- statement:
--   **Lemma 12.** For $U_\varphi=g\circ V$ ($g$ increasing convex), a continuous technology space $\mathcal L=[a,b]$ and $l_0\in(a,b)$: under $\hat f_{l_0}$, [OC-C] is tight for all $s\ge l_0$: $\int_{l>s}U_\varphi(\mu,l)\,d\hat f_{l_0}=\int_{l>s}U_\varphi(\mu,s)\,d\hat f_{l_0}$.
--
--   Differences from the source:
--   - reading: "increasing convex g" → strictly increasing convex g; reason: as in Assumption 1 (see RobustTechReg.Setting)
--   - reading: µ*_{U_φ}(L) → the convention µ*_{U_φ}(L) = 1 (p. 75); reason: used for [OC-S] at the top level, where the extremal distributions put belief 1
--   - reading: "l₀ ∈ int L" and the construction on [l₀, L] (integration by parts in dl) → L = [a, b] an interval and l₀ ∈ (a, b); reason: the construction and its proof are on an interval of levels
--   - encoding: f̂_{l₀} → any distribution with the defining properties of p. 75 (IsFhat); reason: these properties determine f̂_{l₀}
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Lemma 12, p. 75

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_d3.hex_47.Def_RobustTechReg_InducesWeakOptimism
import Definitions.hex_38.hex_10.Def_RobustTechReg_SolvesNStar

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Lemma 12** (arXiv:2408.17398v2, Lemma 12, p. 75). Under `f̂_{l₀}`, [OC-C] is tight for all
levels `s ≥ l₀`: `∫_{l>s} U_φ(µ,l) df̂_{l₀} = ∫_{l>s} U_φ(µ,s) df̂_{l₀}`.

**Formalization Note** Context of the proof of Lemma 11: `U_φ = g ∘ V` with `g` increasing convex,
`L = [a, b]` a continuous technology space (the construction and its proof by integration by parts
run over the interval `[l₀, L]`), and `l₀ ∈ int L`. `f̂_{l₀}` is any distribution with the
properties that define it on p. 75 (`IsFhat`). -/
theorem lemma_12 (L : TechSpace) (a b : ℝ) (hL : L.carrier = Set.Icc a b) (v : StatePayoff)
    (hv : IsPrincipalPayoff v) (g : ℝ → ℝ) (hg : StrictMono g) (hgc : ConvexOn ℝ Set.univ g)
    (l₀ : ℝ) (hl₀ : l₀ ∈ Set.Ioo a b) (f : Measure (ℝ × ℝ)) (hf : IsFhat L (v.comp g) l₀ f)
    (s : ℝ) (hs : s ∈ L.carrier) (hls : l₀ ≤ s) :
    ∫ p in {p : ℝ × ℝ | s < p.2}, (v.comp g).ind p.1 p.2 ∂f =
      ∫ p in {p : ℝ × ℝ | s < p.2}, (v.comp g).ind p.1 s ∂f := by sorry

end RobustTechReg
