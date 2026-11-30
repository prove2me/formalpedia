-- Prove2me | Theorems.hex_b2.hex_bf.Thm_AutomaticSelfReduction_Lifting_expError_swap
-- name    : AutomaticSelfReduction.Lifting.expError_swap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:55:57.682632+00:00
-- url     : https://prove2.me/theorems/b2bfe4d9-5933-51a3-816e-ca52e5ce869d
-- title:
--   Expected error of a black algorithm on the colour-swapped graph
-- statement:
--   Let $A'$ be a $T$-round algorithm for degree-$\delta$ active nodes, run on the colour-swapped graph $G^{\mathrm{sw}}$ of a $(\Delta,\delta)$-biregular graph $G$, and let $\Pi'$ be a problem for $(\delta,\Delta)$-biregular graphs. The expected error of $A'$ on $G^{\mathrm{sw}}$ equals the expectation, over the randomness of $G$ itself, of the error of the labelling in which every black node $v$ of $G$ applies $A'$ to its own state after $T$ rounds of the execution on $G$ and writes the result on its edges through its own port order:
--
--   $$
--   \mathbb E_{G^{\mathrm{sw}}}\bigl[\operatorname{err}_{\Pi'}(A')\bigr]=\mathbb E_{G}\bigl[\operatorname{err}_{\Pi'}\bigl(e\mapsto A'(s,x^{(T)}_{v(e)})(\sigma_{v(e)}^{-1}(e))\bigr)\bigr].
--   $$
--
--   This identifies an execution on the swapped graph with the execution on $G$, so that the outputs of the black algorithm and of the original white algorithm can be compared on the same probability space.
-- source:
--   Balliu, d'Amore, Olivetti, Distributed Lower Bounds via Automatic Self-Reduction, STOC 2027 submission #338, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/338.pdf, §4 'White and black algorithms' (printed p. 12)

import Definitions.hex_b3.hex_49.Def_AutomaticSelfReduction_Lifting_Local

open MeasureTheory

namespace AutomaticSelfReduction.Lifting

theorem expError_swap {S : Type} [MeasurableSpace S] (μ : Measure S)
    {L : Type} [DecidableEq L] {n Δ δ T : ℕ} (P' : Problem L δ Δ) (A' : Algorithm S L δ Δ T)
    (G : Instance n Δ δ) :
    expError P' μ A' G.swap =
      ∫⁻ ω, ((whiteError P' G.swap (fun e : Fin G.nB × Fin δ =>
                A'.rule ω.1 ((states G ω T).2 e.1) ((ω.2.2 e.1).1.perm.symm e.2)) +
              blackError P' G.swap (fun e : Fin G.nB × Fin δ =>
                A'.rule ω.1 ((states G ω T).2 e.1) ((ω.2.2 e.1).1.perm.symm e.2)) : ℕ) : ENNReal)
        ∂(randMeasure μ G) := by sorry

end AutomaticSelfReduction.Lifting
