-- Prove2me | Theorems.hex_86.hex_83.Thm_PersuasionStopping_lemma_6
-- name    : PersuasionStopping.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:49:56.274171+00:00
-- url     : https://prove2.me/theorems/8683d51f-4b4a-58da-a898-60f523b24ee6
-- title:
--   Lemma 6 — continuum direct communication: (P) and (R1) have the same value, and solutions of (R1) are implemented by simple recommendations
-- statement:
--   In the continuum framework of §5.1: (i) the values of (P) and (R1) coincide; (ii) for every solution $g$ of (R1) there is a distribution $f$ over $\Delta([0,1])\times T$ with $E_f[\mu]=\mu_0$ whose mean projection is $g$, and the simple recommendation of $f$ (Definition 2) is feasible and obedient, with $E[V]=\int V\,dg$ equal to the value of (P).
--
--   Differences from the source:
--   - reading: "implemented in the original game by a simple recommendation strategy in the sense of Definition 2" → clause (ii): f with mean projection g, its simple recommendation feasible, obedient and attaining ∫ V dg = value of (P); reason: the proof: "We can still define a simple recommendation as we did in Definition 2"
--   - encoding: a càdlàg martingale in ∆([0,1]) → μ_t(B) a real martingale for every Borel B; t ↦ ∫ φ dμ_t càdlàg for every bounded continuous φ (weak topology); path properties a.s.; reason: standard encoding of measure-valued martingales
--   - encoding: optimal values → sSup / iSup in EReal; reason: no default values
--   - encoding: continuum: U, V functions of the posterior mean → ContModel with U, V : ℝ → ℝ → ℝ on [0,1] × T, bounded, Borel, U(·,t) convex, U(m,·) nonincreasing (ContModel.Standing); reason: §5.1: the flow utilities are linear in the state (p. 17); the §2.1 properties carry over
-- source:
--   A. Koh, S. Sanguanmoo, W. Zhong, Persuasion and Optimal Stopping, arXiv:2406.12278v4, Lemma 6, p. 31

import Mathlib
import Definitions.hex_5b.hex_7b.Def_PersuasionStopping_Continuum

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace PersuasionStopping

/-- **Lemma 6** (Continuum direct communication; arXiv:2406.12278v4, Lemma 6, p. 31). Under the
continuum-state framework of §5.1, (P) and (R1) have the same optimal value, and any solution `g` to
(R1) is implemented in the original game by a simple recommendation strategy in the sense of
Definition 2: there is a distribution `f` over `Δ([0, 1]) × T` with `E_f[μ] = μ0` whose mean
projection is `g`, and the simple recommendation of `f` is feasible and obedient and attains
`E[V] = ∫ V dg`, the value of (P). -/
theorem lemma_6 (C : ContModel) (hC : C.Standing) :
    C.valuePC = C.valueR1 ∧
    ∀ g : Measure (ℝ × ℝ), C.SolvesR1 g →
      ∃ f : Measure (Measure ℝ × ℝ), C.InDeltaMu0B f ∧ meanProj f = g ∧
        C.IsFeasibleC f (simpleFiltrationC f) (fun s ω => simplePathC f ω s) ∧
        C.IsObedientC f (simpleFiltrationC f) (fun s ω => simplePathC f ω s) Prod.snd ∧
        C.stopValueVC f (fun s ω => simplePathC f ω s) Prod.snd = ∫ p, C.V p.1 p.2 ∂g ∧
        ((C.stopValueVC f (fun s ω => simplePathC f ω s) Prod.snd : ℝ) : EReal) =
          C.valuePC := by sorry

end PersuasionStopping
