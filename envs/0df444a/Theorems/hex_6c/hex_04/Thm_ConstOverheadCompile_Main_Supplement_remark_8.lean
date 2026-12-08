-- Prove2me | Theorems.hex_6c.hex_04.Thm_ConstOverheadCompile_Main_Supplement_remark_8
-- name    : ConstOverheadCompile.Main.Supplement.remark_8
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-06T20:40:45.790233+00:00
-- url     : https://prove2.me/theorems/6c04ff47-b9d3-5225-8a38-7c01655448ab
-- title:
--   Remark 8 — worst-case T-count for arbitrary Z rotations with an explicit sublinear remainder
-- statement:
--   For an absolute constant C, every adaptive input circuit with unlimited Cliffords and at most G ≥ 1 non-Clifford single-qubit Z rotations per branch has an adaptive Clifford+T implementation with full diamond-norm error at most 1/√G and worst-case T-count at most 8G + C G^(3/4) log(2G). Since G^(3/4) log(2G) = o(G), this implies the printed 8G + o(G) statement. Clifford rotations by integer multiples of π/2 are free.
--
--   The explicit remainder is a consequence of the proof. The grid of size Θ(G^(3/4)) in Section 3 costs O(G^(3/4) log(2G)) gates to prepare by Eq. (25). For m ≥ 2G, the probability of more than m injections is at most exp(−(m−2G)²/(2m)) by Eq. (16)'s binomial comparison and Hoeffding's inequality. Taking L = log(8√G) and m = ⌈2G + 4√(GL) + 4L⌉ makes that probability at most 1/(8√G). Truncating at 2m total calls allows at most m phase halvings since every prefix has at most as many halvings as injections. Each halving uses four T gates. Conditional randomized rounding can use independent fair Clifford-generated bits to approximate the rounding probabilities to the required accuracy without spending any T gates.
-- source:
--   Chenyi Zhang, Xinyu Tan, Robin Kothari, David Gosset and Craig Gidney, Quantum circuit compilation with constant overhead, STOC 2027 submission 397, SHA-256 b848604016de1821f5f693c59f328e0b2a9e535bca0b37bb664e6f40dbe3681f. Remark 8 on p. 9, Eq. (25) on p. 9, the alternating calls and binomial domination on p. 7, Remark 4 on pp. 7–8, and Remark 5 on p. 8.

import Mathlib
import Definitions.hex_a2.hex_9e.Def_ConstOverheadCompile_Main_GateSets
import Definitions.hex_9c.hex_e3.Def_ConstOverheadCompile_Main_AdaptiveCircuit
import Definitions.hex_d5.hex_8b.Def_ConstOverheadCompile_Main_Supplement_TCount

namespace ConstOverheadCompile.Main.Supplement

open QAlgorithms ConstOverheadCompile.Main

/-- Remark 8, p.9, with the explicit sublinear remainder from its construction. For at most
G non-Clifford Z rotations per input branch, the initial grid states cost O(G^(3/4) log(2G))
and the extra calls needed for the inverse-square-root error cutoff cost O(sqrt(G log(2G))).
Both bounds are uniform over the Clifford part of the input. -/
theorem remark_8 :
    ∃ C : ℝ, 0 < C ∧ ∀ (n G : ℕ), 1 ≤ G →
      ∀ A : AdaptiveCircuit CliffordRot n, A.maxCountIn nonCliffordRot ≤ G →
        ∃ (a : ℕ) (A' : AdaptiveCircuit CliffordTS (n + a)),
          (A'.maxCountIn {tGate} : ℝ) ≤ 8 * (G : ℝ) +
            C * (G : ℝ) ^ (3 / 4 : ℝ) * Real.log (2 * (G : ℝ)) ∧
          DiamondClose A'.dataChannelRef A.channelRef (1 / Real.sqrt G) := by sorry

end ConstOverheadCompile.Main.Supplement
