-- Prove2me | Theorems.hex_90.hex_be.Thm_IdentifyControl_theorem_C_4_hard
-- name    : IdentifyControl.theorem_C_4_hard
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:07:28.778483+00:00
-- url     : https://prove2.me/theorems/90beea2d-4dcc-5102-aebd-182c554fe90d
-- title:
--   Theorem C.4 (hardness) — identifying-set completion for all $s$-$t$-paths is $\Sigma^p_2$-hard
-- statement:
--   The problem of Theorem C.4 is $\Sigma^p_2$-hard, even when restricted to instances in which every prescribed arc lies on an $s$-$t$-path.
--
--   The problem: given a digraph $D = (V, E)$, two nodes $s, t \in V$, a set $\bar E \subseteq E$ and $k \in \mathbb N$, decide whether there is a set $S \subseteq E$ with $|S| \le k$ such that $S \cup \bar E$ is identifying for
--
--   $$
--   X = \{\chi_P : P \text{ is an } s\text{-}t\text{-path in } D\},
--   $$
--
--   that is, any two distinct $s$-$t$-paths differ on some arc of $S \cup \bar E$.
--
--   Hardness means: every language in $\Sigma^p_2$ (over any finite nonempty alphabet) reduces to this problem by a polynomial-time many-one reduction, and the reduction can be chosen so that all its output instances satisfy the restriction that for each $e \in \bar E$ there is an $s$-$t$-path $P$ with $e \in P$.
--
--   This is the hardness half of Theorem C.4; it is the starting point of the final reduction (the bundle gadget) in the proof of Theorem 4.11.
--
--   **Formalization Note** Stated with `Sigma2HardOn` of the definition `IdentifyControl_Complexity`, on codes `CompletionInst.enc`; $\Sigma^p_2$ and polynomial time are those of the published `BudgetCoreExchange.Sigma2P` and `CookPvsNP` model. It is the second conjunct of the milestone `IdentifyControl.theorem_C_4`.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, Appendix C, Theorem C.4, p. 24 (PDF 25) (the Σᵖ₂-hardness part, with the restriction stated in its last sentence)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_84.hex_b5.Def_BudgetCoreExchange_Sigma2P
import Definitions.hex_6b.hex_3f.Def_IdentifyControl_Complexity
import Definitions.hex_23.hex_27.Def_IdentifyControl_BundleGadget

set_option autoImplicit false

namespace IdentifyControl

theorem theorem_C_4_hard :
    Sigma2HardOn CompletionInst.enc
      (fun I : CompletionInst => ∀ e ∈ I.Ebar, ∃ P, I.G.toDigraph.IsPath I.s I.t P ∧ e ∈ P)
      (fun I : CompletionInst =>
        ∃ S : Finset (Fin I.G.arcs.length), S.card ≤ I.k ∧
          IsIdentifying (I.G.toDigraph.Xpath I.s I.t) (S ∪ I.Ebar)) := by sorry

end IdentifyControl
