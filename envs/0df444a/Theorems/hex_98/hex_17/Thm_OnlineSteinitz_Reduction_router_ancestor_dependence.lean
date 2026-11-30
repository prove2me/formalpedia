-- Prove2me | Theorems.hex_98.hex_17.Thm_OnlineSteinitz_Reduction_router_ancestor_dependence
-- name    : OnlineSteinitz.Reduction.router_ancestor_dependence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:33:30.341022+00:00
-- url     : https://prove2.me/theorems/981728fc-9111-40b2-89b7-b7501863be85
-- title:
--   The stream reaching a node depends only on its strict ancestors' tapes
-- statement:
--   Fix signers $(r_u)$, a stream $xs$ and an internal node $u$ of the position tree. Let $\omega$ and $\omega'$ be two tape assignments which agree at every strict ancestor of $u$ (internal nodes whose interval strictly contains $I_u$). Then the sequence of vectors received by $u$ is the same in the run with tapes $\omega$ and in the run with tapes $\omega'$.
--
--   This is the observation used in Lemma 2.3 and in the proof of Theorem 2.1: conditioning on the complete tapes of the strict ancestors of $u$ fixes the entire stream reaching $u$, while the tape of $u$ itself remains independent.
-- source:
--   Matteo Russo and Jiaye Wei, The Online Steinitz Problem, STOC 2027 submission #22, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/22.pdf, proof of Lemma 2.3 (p.9) and proof of Theorem 2.1 (i) (p.10)

import Definitions.hex_5c.hex_a3.Def_OnlineSteinitz_Reduction_Analysis

open scoped BigOperators
namespace OnlineSteinitz.Reduction

theorem router_ancestor_dependence {T : ℕ} {E Ω : Type*} (rules : Node T → Signer E Ω)
    (xs : List E) (u : Node T) (hu : u ∈ internalNodes T) (η η' : Node T → Ω)
    (h : ∀ w ∈ ancestors u, η w = η' w) :
    ((execute rules η xs).localHistory u).map Visit.vector =
      ((execute rules η' xs).localHistory u).map Visit.vector := by sorry

end OnlineSteinitz.Reduction
