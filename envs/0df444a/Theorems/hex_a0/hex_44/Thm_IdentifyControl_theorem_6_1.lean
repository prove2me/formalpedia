-- Prove2me | Theorems.hex_a0.hex_44.Thm_IdentifyControl_theorem_6_1
-- name    : IdentifyControl.theorem_6_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:59:53.053138+00:00
-- url     : https://prove2.me/theorems/a0440282-3db6-569c-ba31-513ab7b072b5
-- title:
--   Theorem 6.1 — a $2\ln|X|$-approximation for minimum-weight identifying sets of an explicit $X\subseteq\{0,1\}^E$
-- statement:
--   There is a polynomial-time $2\ln|X|$-approximation algorithm for the following problem: given $X\subseteq\{0,1\}^E$ (as a list) and weights $w\in\mathbb R^E_{\ge0}$, find an identifying set $S$ for $X$ minimizing $\sum_{e\in S}w_e$: its output is always identifying and has weight at most $2\ln|X|$ times the weight of every identifying set.
--
--   Differences from the source:
--   - encoding: an algorithm running in (oracle-)polynomial time on real input → one program of the deterministic unit-cost real RAM (IdentifyControl.RealRAM; integer constants, exact field operations and comparisons on reals, index arithmetic without multiplication, unit-cost oracle calls) with input layout explicitInput, halting within ((L + 1)(|E| + 1))^c + c, L the length of the list steps on every input; reason: real data have no finite binary code; the real RAM is the standard model for strongly (oracle-)polynomial algorithms and allows no floor or packing tricks
--   - encoding: X ⊆ {0,1}^E given explicitly, |X| → a list of 0/1 vectors on Fin m; |X| the number of distinct listed vectors; ln 0 = 0 in Lean (only for the empty list, where the optimum is 0); reason: the paper's input model of Section 6; same instances
-- source:
--   Klimm and Matuschke, When to Identify Is to Control: On the Controllability of Combinatorial Optimization Problems, arXiv:2602.16311v1, Theorem 6.1, p. 17 (PDF 18)

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_8e.hex_d5.Def_IdentifyControl_RealRAM
import Definitions.hex_03.hex_f8.Def_IdentifyControl_RAMInputs

set_option autoImplicit false

namespace IdentifyControl

/-- **Theorem 6.1** (Klimm and Matuschke, arXiv:2602.16311v1, Theorem 6.1, p. 17 (PDF 18)). There is
a `2 ln |X|`-approximation algorithm for the following problem: given `X ⊆ {0, 1}^E` and weights
`w ∈ ℝ^E_+`, find an identifying set `S` for `X` minimizing `∑_{e ∈ S} w_e`.

**Formalization Note** `X` is given explicitly as a list of 0/1 vectors (`ExplicitInst`, ground set
`Fin m`); `|X|` is the number of distinct listed vectors. An approximation algorithm is a
polynomial-time real-RAM program (`Def_IdentifyControl_RealRAM`, input layout `explicitInput`,
time `((L + 1)(m + 1))^c + c` for a list of length `L`, i.e. polynomial in the input size `|X|·|E|`)
whose output is always identifying and has weight at most `2 ln |X|` times the weight of every
identifying set. For `|X| ≤ 1` the factor is `0` (`ln 1 = 0`, and Lean's `Real.log 0 = 0`), which
the optimum `0` attains. Weights are nonnegative reals. -/
theorem theorem_6_1 :
    ∃ (P : Program) (c : ℕ), ∀ (I : ExplicitInst) (w : Fin I.m → ℝ), (∀ e, 0 ≤ w e) →
      HaltsWithin P noOracle (explicitInput I w).1 (explicitInput I w).2
          (((I.X.length + 1) * (I.m + 1)) ^ c + c) ∧
      IsIdentifying I.toSet (outputSet P noOracle (explicitInput I w).1 (explicitInput I w).2
          (((I.X.length + 1) * (I.m + 1)) ^ c + c) I.m) ∧
      ∀ S' : Finset (Fin I.m), IsIdentifying I.toSet S' →
        ∑ e ∈ outputSet P noOracle (explicitInput I w).1 (explicitInput I w).2
            (((I.X.length + 1) * (I.m + 1)) ^ c + c) I.m, w e ≤
          2 * Real.log I.card * ∑ e ∈ S', w e := by sorry

end IdentifyControl
