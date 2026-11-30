-- Prove2me | Theorems.hex_d1.hex_c8.Thm_AutomaticSelfReduction_Lifting_algorithm_pad
-- name    : AutomaticSelfReduction.Lifting.algorithm_pad
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:50:08.046967+00:00
-- url     : https://prove2.me/theorems/d1c83837-68ff-56e5-ae78-a3e1f2fac368
-- title:
--   Padding an algorithm by an idle round
-- statement:
--   Every $T$-round algorithm $A$ (in the randomized LOCAL model with shared randomness, on $(\Delta,\delta)$-biregular 2-coloured graphs) is also a $(T+1)$-round algorithm: there is a $(T+1)$-round algorithm $A'$ that produces exactly the same edge labelling as $A$ on every graph and under every assignment of randomness, and that outputs a valid white configuration everywhere whenever $A$ does.
--
--   The new algorithm ignores the information gathered in the last round. This is used in the proof of Theorem 5.1 to make the number of rounds even, so that an even number of round-elimination steps returns to the original problem.
-- source:
--   Balliu, d'Amore, Olivetti, Distributed Lower Bounds via Automatic Self-Reduction, STOC 2027 submission #338, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/338.pdf, proof of Theorem 5.1 (printed p. 13): replacing $T$ by $S=2\lceil T/2\rceil$

import Definitions.hex_b3.hex_49.Def_AutomaticSelfReduction_Lifting_Local

open MeasureTheory

namespace AutomaticSelfReduction.Lifting

theorem algorithm_pad {S : Type} [MeasurableSpace S] {L : Type} {Δ δ T : ℕ}
    (A : Algorithm S L Δ δ T) :
    ∃ A' : Algorithm S L Δ δ (T + 1),
      (∀ P : Problem L Δ δ, A.WhiteValid P → A'.WhiteValid P) ∧
      ∀ {n : ℕ} (G : Instance n Δ δ) (ω : Rand S G), output A' G ω = output A G ω := by sorry

end AutomaticSelfReduction.Lifting
