-- Prove2me | Theorems.hex_67.hex_82.Thm_AutomaticSelfReduction_Lifting_girth_swap
-- name    : AutomaticSelfReduction.Lifting.girth_swap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:56:10.269279+00:00
-- url     : https://prove2.me/theorems/678285ad-d2e3-42ca-a4b0-678690e684df
-- title:
--   Exchanging the colours preserves the girth
-- statement:
--   Let $G$ be a $(\Delta,\delta)$-biregular 2-coloured graph and $g\in\mathbb R$. If every cycle of $G$ has length at least $g$, then every cycle of the colour-swapped $(\delta,\Delta)$-biregular graph $G^{\mathrm{sw}}$ (the same graph, with white and black exchanged) has length at least $g$.
--
--   This is used when round elimination is iterated: the active side alternates between the two colours, and the girth hypothesis must be transported to the swapped graphs.
-- source:
--   Balliu, d'Amore, Olivetti, Distributed Lower Bounds via Automatic Self-Reduction, STOC 2027 submission #338, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/338.pdf, §4 (printed p. 11): white and black sides exchange in round elimination

import Definitions.hex_b3.hex_49.Def_AutomaticSelfReduction_Lifting_Local

namespace AutomaticSelfReduction.Lifting

theorem girth_swap {n Δ δ : ℕ} (G : Instance n Δ δ) (g : ℝ) (h : G.GirthAtLeast g) :
    G.swap.GirthAtLeast g := by sorry

end AutomaticSelfReduction.Lifting
