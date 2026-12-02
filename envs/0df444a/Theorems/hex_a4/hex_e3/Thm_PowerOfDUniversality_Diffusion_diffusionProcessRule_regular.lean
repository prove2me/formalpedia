-- Prove2me | Theorems.hex_a4.hex_e3.Thm_PowerOfDUniversality_Diffusion_diffusionProcessRule_regular
-- name    : PowerOfDUniversality.Diffusion.diffusionProcessRule_regular
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:55:02.733567+00:00
-- url     : https://prove2.me/theorems/a4e38664-44e2-5adc-955d-157eca82bdaf
-- title:
--   The diffusion-scaled occupancy process is a measurable, a.s. $\ell_1$-càdlàg random path
-- statement:
--   Consider a JSQ$(d)$ system with $N$ servers, buffer $b$ and arrival rate $\lambda$, given by its primitives on a probability space: a random initial occupancy vector, i.i.d. $\mathrm{Exp}(\lambda+N)$ interarrival times of the uniformizing clock, and i.i.d. marks. Run on these primitives any mark-based dispatch rule (for example JSQ$(d)$ itself, JSQ, MJSQ$(n)$ or JSQ$(n,d)$), and let $\bar Q(t)$, $t\ge0$, be the resulting diffusion-scaled occupancy process. Then
--
--   1. $\omega\mapsto(\bar Q_i(t)(\omega))_{t\ge0,\,i\ge0}$ is measurable for the product $\sigma$-algebra of the coordinates $(t,i)$; and
--   2. almost surely, $t\mapsto\bar Q(t)$ is an $\ell_1$-valued càdlàg path on $[0,\infty)$: every $\bar Q(t)$ is summable, the path is right-continuous in $\ell_1$, and it has left limits in $\ell_1$.
--
--   This is the statement that the process is a random element of $D_{\ell_1}[0,\infty)$ (pp. 4–7), the space in which the weak convergence of Theorem 2.4 takes place.
--
--   **Formalization Note** Almost surely the clock has finitely many points in every bounded interval, so the path is piecewise constant with finitely many jumps there; every state has finitely many nonzero coordinates.
-- source:
--   Mukherjee, Borst, van Leeuwaarden & Whiting, Universality of Power-of-d Load Balancing in Many-Server Systems, arXiv:1612.00723v2, §2.1 (p. 4) and §2.3 (p. 7): the occupancy process and its diffusion scaling as elements of D_S[0, ∞) with the ℓ1 topology

import Mathlib
import Definitions.hex_3d.hex_50.Def_PowerOfDUniversality_Diffusion_Schemes

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion

/-- **Regularity of the diffusion-scaled occupancy process** (§2.1 and §2.3,
Mukherjee, Borst, van Leeuwaarden & Whiting, arXiv:1612.00723v2, pp. 4–7: the process lives in
`D_{ℓ¹}[0, ∞)`). For a JSQ(d) system and any mark-based dispatch rule run on its primitives, the
diffusion-scaled occupancy process is a measurable path-valued random element (for the product
σ-algebra of the coordinates `(t, i)`), and almost surely its path is an `ℓ¹`-valued càdlàg path. -/
theorem diffusionProcessRule_regular {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N d : ℕ) (lam : ℝ) (b : ℕ∞) (Q₀ : Ω → ℕ → ℕ) (E : Ω → ℕ → ℝ) (M : Ω → ℕ → Mark)
    (h : IsJSQdSystem P N d lam b Q₀ E M) (pos : Mark → ℕ) :
    AEMeasurable (fun ω (t : ℝ≥0) => diffusionProcessRule b N pos (Q₀ ω) (E ω) (M ω) t) P ∧
      ∀ᵐ ω ∂P, IsCadlagL1 (diffusionProcessRule b N pos (Q₀ ω) (E ω) (M ω)) := by sorry

end PowerOfDUniversality.Diffusion
