-- Prove2me | Theorems.hex_a0.hex_08.Thm_AutomaticSelfReduction_Lifting_local_view_law
-- name    : AutomaticSelfReduction.Lifting.local_view_law
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:22:30.289053+00:00
-- url     : https://prove2.me/theorems/a0082229-722b-40f9-b36f-3182c3d41d1b
-- title:
--   High-girth neighbourhoods have the law of the canonical tree
-- statement:
--   Let $G$ be a $(\Delta,\delta)$-biregular 2-coloured graph of girth at least $2t+5$, let $(S,\mu)$ be a shared-randomness space and let $v$ be a black node. There is a measurable map $\Psi$ from the randomness of $G$, enlarged by an independent auxiliary random variable, to the canonical tree model (definition `AutomaticSelfReduction_Lifting_Canon`) such that
--
--   1. the pair (shared sample, $\Psi$) has law $\mu\otimes\mathrm{rootMeasure}(\delta,\Delta,t)$;
--   2. on every execution, the state of $v$ after $t$ rounds is the canonical root state of $\Psi$, and for every port $j$ of $v$ the state after $t+1$ rounds of the white neighbour $u_j$ at port $j$, as well as the port of $u_j$ leading to $v$, are the canonical ones computed from $\Psi$.
--
--   Since the radius-$(t+2)$ neighbourhood of $v$ is a tree, its random bits and port orders, read along the ports, have the law of independent fresh randomness on a tree.
-- source:
--   Balliu, d'Amore, Olivetti, Distributed Lower Bounds via Automatic Self-Reduction, STOC 2027 submission #338, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/338.pdf, proof of Lemma 5.3 (printed p. 14) and §5.4 (printed pp. 20-21): with girth at least $2T+3$ the radius-$(T+1)$ neighbourhood of a node is a tree

import Definitions.hex_f7.hex_2c.Def_AutomaticSelfReduction_Lifting_Canon

open MeasureTheory

namespace AutomaticSelfReduction.Lifting

theorem local_view_law {S : Type} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    {n Δ δ : ℕ} (G : Instance n Δ δ) (t : ℕ) (hg : G.GirthAtLeast (2 * t + 5)) (b : Fin G.nB) :
    ∃ (J : Type) (_ : MeasurableSpace J) (ν : Measure J) (_ : IsProbabilityMeasure ν)
      (Ψ : Rand S G × J → Tape × (Fin δ → CTree Δ δ (t + 2))),
      Measurable Ψ ∧
      MeasurePreserving (fun z : Rand S G × J => (z.1.1, Ψ z)) ((randMeasure μ G).prod ν)
        (μ.prod (rootMeasure δ Δ t)) ∧
      ∀ z : Rand S G × J, (states G z.1 t).2 b = rstate t (Ψ z).1 (Ψ z).2 ∧
        ∀ j : Fin δ,
          (states G z.1 (t + 1)).1 (G.edge.symm (b, (z.1.2.2 b).1.perm j)).1 =
              dsp t (rstate t (Ψ z).1 (Ψ z).2) j ((Ψ z).2 j) ∧
          (z.1.2.1 (G.edge.symm (b, (z.1.2.2 b).1.perm j)).1).1.perm.symm
              (G.edge.symm (b, (z.1.2.2 b).1.perm j)).2 =
            ((Ψ z).2 j : (Tape × Fin Δ) × (Fin Δ → CTree δ Δ (t + 1))).1.2 := by sorry

end AutomaticSelfReduction.Lifting
