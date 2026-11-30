-- Prove2me | Theorems.hex_94.hex_0c.Thm_HypergraphUnreliability_FPRAS_Discrete_budget_polytime
-- name    : HypergraphUnreliability.FPRAS.Discrete.budget_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:00:21.547477+00:00
-- url     : https://prove2.me/theorems/940ccbab-427c-4851-9e00-47b4abc87070
-- title:
--   The discrete sampler's bit budget is computable in polynomial time
-- statement:
--   The map $w\mapsto\mathrm{cnt}(B(w))\,w$ is computable in polynomial time by a multi-tape Turing machine. Here $B(w)$ is the total number of random bits of the discrete protected-pair sampler on the input $x$ when $w$ encodes $x$, and $0$ otherwise. The count code $\mathrm{cnt}(b)$ writes the binary digits of $b$, each preceded by a $1$, and ends with a $0$.
--
--   This is the first deterministic phase of the fair-bit machine for the discrete sampler. The budget is $r\,S\,n^2\cdot 2mL\,Q$ with $L=n\beta+n$, $S=512\binom n2\lceil\varepsilon^{-1}\rceil^2+1$ and $r=2b_\delta+1$. Its binary length is polynomial in the encoding length.
--
--   **Formalization Note.** Polynomial time is Complexitylib's `Turing.MultiTapeTM.ComputableInPolyTime` with identity encodings. $B$ is `Discrete.bridgeBudget` of definition `HypergraphUnreliability_FPRAS_DiscreteMachine`.
-- source:
--   Zheng, A Fully Polynomial Randomized Approximation Scheme for Hypergraph Unreliability, STOC 2027 submission #37, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/37.pdf, Theorem 1.1 (p. 2): polynomial running time, here for the discrete sampler.

import Mathlib
import Definitions.hex_63.hex_0d.Def_HypergraphUnreliability_FPRAS_DiscreteMachine
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime

noncomputable section

namespace HypergraphUnreliability.FPRAS

theorem Discrete.budget_polytime :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun w => bridgeCountCode (Discrete.bridgeBudget w) ++ w)
      (Function.Embedding.refl (List Bool)) (Function.Embedding.refl (List Bool)) := by sorry

end HypergraphUnreliability.FPRAS
