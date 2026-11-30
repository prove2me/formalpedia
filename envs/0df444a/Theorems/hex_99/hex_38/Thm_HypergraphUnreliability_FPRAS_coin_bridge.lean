-- Prove2me | Theorems.hex_99.hex_38.Thm_HypergraphUnreliability_FPRAS_coin_bridge
-- name    : HypergraphUnreliability.FPRAS.coin_bridge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:59:43.640252+00:00
-- url     : https://prove2.me/theorems/9938df38-799b-5793-8243-35c043353c6c
-- title:
--   From two polynomial-time deterministic machines to one fair-bit machine
-- statement:
--   Let $B$ map bit words to natural numbers and $F$ map bit words to bit words. Suppose that
--
--   1. the map $w\mapsto \mathrm{cnt}(B(w))\,w$ (the count code of $B(w)$ followed by $w$) is computable in polynomial time by a multi-tape Turing machine, and
--   2. $F$ is computable in polynomial time by a multi-tape Turing machine.
--
--   Then there are a fair-bit machine $M$ and a polynomial $p$ such that, for every input word $w$ and every random tape $\tau$ of at least $B(w)$ bits, $M$ halts on $w$ with tape $\tau$ within $p(|w|+B(w))$ steps, consumes at most that many tape bits, and writes
--   $$F\big(\mathrm{bridge}(w,\ \tau_1\cdots\tau_{B(w)})\big).$$
--
--   The machine computes the count, draws exactly $B(w)$ fair bits, and runs the deterministic machine for $F$. This turns a fixed-budget randomized algorithm, written as an ordinary function of its input and its random bits, into an algorithm on the fair-bit machine model of Theorem 1.1. The step bound is polynomial in $|w|+B(w)$, which allows a bit budget that is polynomial in the resource size but exponential in the input length (as $\lceil\varepsilon^{-1}\rceil$ is).
--
--   **Formalization Note.** Polynomial time is Complexitylib's `Turing.MultiTapeTM.ComputableInPolyTime` with the identity encodings of bit words. The codes $\mathrm{cnt}$ and $\mathrm{bridge}$ are those of definition `HypergraphUnreliability_FPRAS_CoinBridge`.
-- source:
--   Zheng, A Fully Polynomial Randomized Approximation Scheme for Hypergraph Unreliability, STOC 2027 submission #37, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/37.pdf, Theorem 1.1 (p. 2), model of computation; machine model of definition HypergraphUnreliability_FPRAS_Machine.

import Mathlib
import Definitions.hex_54.hex_a8.Def_HypergraphUnreliability_FPRAS_Machine
import Definitions.hex_4a.hex_23.Def_HypergraphUnreliability_FPRAS_CoinBridge
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime

noncomputable section

namespace HypergraphUnreliability.FPRAS

theorem coin_bridge (B : List Bool → ℕ) (F : List Bool → List Bool)
    (h1 : Turing.MultiTapeTM.ComputableInPolyTime (fun w => bridgeCountCode (B w) ++ w)
      (Function.Embedding.refl (List Bool)) (Function.Embedding.refl (List Bool)))
    (h3 : Turing.MultiTapeTM.ComputableInPolyTime F
      (Function.Embedding.refl (List Bool)) (Function.Embedding.refl (List Bool))) :
    ∃ (M : CoinMachine) (p : Polynomial ℕ), ∀ (w tape : List Bool), B w ≤ tape.length →
      M.RunsWithin w tape (p.eval (w.length + B w)) (F (bridgeInput w (tape.take (B w)))) := by sorry

end HypergraphUnreliability.FPRAS
