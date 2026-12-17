-- Prove2me | Theorems.hex_52.hex_af.Thm_IncompatRoI_example_2
-- name    : IncompatRoI.example_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:43.299744+00:00
-- url     : https://prove2.me/theorems/52af014d-537a-5118-96cd-839c7d1d8f5b
-- title:
--   Example 2 — POVM (E20): $I=1-p$, bound $2(\sqrt{2-p}-1)^2$, HM $(1-p)^2/144$
-- statement:
--   Let $p\in[0,1]$ and let $E$ be the six-outcome qubit POVM (E20) with effects $\frac{1-p}{3}|\pm a\rangle\langle\pm a|+\frac p6 1_A$, $a\in\{x,y,z\}$. Then:
--   1. every effect has operator norm $\frac{2-p}6$, and $1_A$ minus every effect has operator norm $\frac{6-p}6$;
--   2. the robustness of measurement is $I(E)=1-p$;
--   3. the robustness-based bound with $d=2$ equals $2(\sqrt{2-p}-1)^2$;
--   4. the Heinosaari–Miyadera expression equals $\frac{(1-p)^2}{144}$.
--
--   These are the two bounds compared in Fig. 3 of the paper.
--
--   Differences from the source:
--   - encoding: I defined as a minimum → the real `sInf` of the same feasible set; reason: the feasible sets are nonempty and bounded below by 0, so `sInf` is the minimum value; attainment is not asserted
--   - reading: the norms stated for the effect of |+x⟩ → the same norms for all six effects; reason: the six effects are unitarily equivalent (Pauli symmetry), and the HM supremum ranges over all of them
--   - encoding: outcomes ±x, ±y, ±z → indices 0,…,5 in the order +x, −x, +y, −y, +z, −z; reason: relabelling of a six-element outcome set
-- source:
--   arXiv:2605.11924v3, Example 2, p. 32

import Mathlib
import Definitions.hex_3e.hex_1d.Def_IncompatRoI_Robustness
import Definitions.hex_c2.hex_46.Def_IncompatRoI_Examples

open scoped Matrix ComplexOrder

namespace IncompatRoI

/-- arXiv:2605.11924v3, **Example 2**, p. 32. For `p ∈ [0, 1]` and the six-outcome qubit POVM
(E20): every effect has operator norm `(2 - p)/6` and `1 - effect` has operator norm `(6 - p)/6`;
the robustness of measurement is `1 - p`; the robustness-based bound with `d = 2` is
`2(√(2 - p) - 1)²`; the HM expression is `(1 - p)²/144`. -/
theorem example_2 (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (∀ k, opNorm (e20POVM p k) = (2 - p) / 6 ∧ opNorm (1 - e20POVM p k) = (6 - p) / 6) ∧
      robMeas (e20POVM p) = 1 - p ∧
      2 * (Real.sqrt (robMeas (e20POVM p) + 1) - 1) ^ 2 / ((Fintype.card (Fin 2) : ℝ) - 1) =
        2 * (Real.sqrt (2 - p) - 1) ^ 2 ∧
      hmBound (e20POVM p) = (1 - p) ^ 2 / 144 := by sorry

end IncompatRoI
