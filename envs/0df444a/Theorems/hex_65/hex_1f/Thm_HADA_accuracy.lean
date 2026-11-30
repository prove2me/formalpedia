-- Prove2me | Theorems.hex_65.hex_1f.Thm_HADA_accuracy
-- name    : HADA.accuracy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:10:45.650122+00:00
-- url     : https://prove2.me/theorems/651fdf87-78ba-5674-9797-aaced5632f18
-- title:
--   Accuracy on the good event (Propositions 3.4 and 3.5)
-- statement:
--   Consider one run of the mechanism with $p\ge2$ blocks, threshold $\tau$, correction limits $B_e=\lceil32/(4^e\tau^2)\rceil$ and enough fuel. Suppose every noise coordinate has magnitude at most $\tau/64$ (in units of the grid $\gamma\le\tau/64$), every learned block $j$ has reference weights $u_j$ in the capped simplex with $R_j(u_j)\le(2^{-j}p^{-1/2})^2$ that are $\tau/64$-accurate for every query of the run, and the uniform anchor is $\tau/32$-accurate. Then the run answers all $k$ queries and every answer $a_t$ satisfies
--   $$|a_t-\mathbb E_Pf_t|\le4p\tau.$$
--   The proof is the potential argument: every correction on edge $e$ decreases $\Psi=\sum_j4^j[\Phi_j(G_j)-(\frac\tau4\langle G_j,u_j\rangle-R_j(u_j))]$ by at least $4^e\tau^2/16$.
-- source:
--   Gribelyuk–Lin–Lyu–Majid–Woodruff–Yu–Zhou, Adaptive Data Analysis and Adversarial Robustness on Insertion-Deletion Streams, STOC 2027 submission #1116, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1116.pdf, Propositions 3.4 and 3.5, pp.21–22

import Mathlib
import Definitions.hex_bd.hex_8a.Def_HADA_Defs
import Definitions.hex_b7.hex_61.Def_NondualOpt_cappedSimplex
import Definitions.hex_8b.hex_54.Def_HierADA_penalty

set_option autoImplicit false

open MeasureTheory IsRandomnessNecessaryADA.Plain

namespace HADA

/-- **Accuracy on the good event (Propositions 3.4 and 3.5).** Deterministic: if every noise
coordinate is small, every learned block has near-uniform reference weights accurate for all the
queries of the run, and the uniform anchor is accurate, then the run answers all `k` queries and
every answer is within `4pτ` of the population mean. -/
theorem accuracy {X : Type} [Fintype X] (prm : Prm) (P : PMF X)
    (S : (j : Fin prm.p) → Fin (prm.n j) → X) (Q : List ℤ → StatisticalQuery X) (ω : Seed prm)
    (hp : 2 ≤ prm.p) (hτ : 0 < prm.τ) (hγ : 0 < prm.γ) (hγτ : prm.γ ≤ prm.τ / 64)
    (hB : ∀ e, e + 1 < prm.p → prm.B e = ⌈32 / ((4 : ℝ) ^ e * prm.τ ^ 2)⌉₊)
    (hBmax : ∀ e, e + 1 < prm.p → prm.B e ≤ prm.Bmax)
    (hF : ((2 * prm.p - 1 : ℕ) : ℝ) * (prm.k + 16 / prm.τ ^ 2 + 1) < prm.F)
    (hn : ∀ j, 1 ≤ prm.n j)
    (hnoise : ∀ c i, prm.γ * |(ω c i : ℝ)| ≤ prm.τ / 64)
    (href : ∀ j : Fin prm.p, j.val + 1 < prm.p →
      ∃ u ∈ NondualOpt.cappedSimplex (prm.n j) 8,
        HierADA.penalty (prm.n j) u ≤ (1 / (2 ^ j.val * Real.sqrt prm.p)) ^ 2 ∧
        ∀ t < prm.k,
          |∑ i, u i * (Q ((fold (trans prm S Q ω)).ans.take t) (S j i) : ℝ) -
            populationMean P (Q ((fold (trans prm S Q ω)).ans.take t))| ≤ prm.τ / 64)
    (hanchor : ∀ j : Fin prm.p, j.val + 1 = prm.p → ∀ t < prm.k,
      |∑ i, (1 / (prm.n j : ℝ)) * (Q ((fold (trans prm S Q ω)).ans.take t) (S j i) : ℝ) -
        populationMean P (Q ((fold (trans prm S Q ω)).ans.take t))| ≤ prm.τ / 32) :
    (fold (trans prm S Q ω)).ans.length = prm.k ∧
      ∀ t (ht : t < (fold (trans prm S Q ω)).ans.length),
        |prm.γ * ((fold (trans prm S Q ω)).ans[t] : ℝ) -
          populationMean P (Q ((fold (trans prm S Q ω)).ans.take t))| ≤ 4 * prm.p * prm.τ := by sorry

end HADA
