-- Prove2me | Theorems.hex_9b.hex_e1.Thm_QBehNSA_proposition_S9
-- name    : QBehNSA.proposition_S9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:16:20.071156+00:00
-- url     : https://prove2.me/theorems/9be17d41-bb88-5a75-9d3b-4fece017f0a9
-- title:
--   Proposition S9 — $p_2$ is classical local, and no $C$ between $\mathcal C_q$ and $\mathcal C_{qc}$ is semianalytic at $p_2$
-- statement:
--   The behavior $p_2$ is classical local (a convex combination of deterministic behaviors). Every set $C$ with $\mathcal C_q\subseteq C\subseteq\mathcal C_{qc}$ fails to be semianalytic at $p_2$: there is no open neighbourhood $U$ of $p_2$ in $\mathbb R^{64}$ and no finite collection of real analytic functions on $U$ whose signs, combined by a finite Boolean formula, describe $C\cap U$.
--
--   Differences from the source:
--   - encoding: inputs $i,j\in\{1,2,3,4\}$, outputs $a,b\in\{0,1\}$, $p\in\mathbb R^{64}$ with the Euclidean topology → inputs `Fin 4` $=\{0,\dots,3\}$, outputs `Fin 2`, $p$ a function on `Fin 2 × Fin 2 × Fin 4 × Fin 4` with the product topology; reason: relabelling of the inputs; the product topology on $\mathbb R^{64}$ is the Euclidean topology
--   - encoding: an arbitrary complex Hilbert space in $\mathcal C_{qc}$ → a complete complex inner product space `H : Type` (universe 0); reason: every Hilbert space is unitarily equivalent to $\ell^2(I)$ for a set $I$ in `Type`, so the set is unchanged
--   - encoding: finitely many real analytic functions on an open $U\ni p_2$ whose signs, combined by a finite Boolean formula, describe $C\cap U$ → functions on $\mathbb R^{64}$ analytic on a neighbourhood of every point of $U$ and a set of sign vectors describing $C\cap U$; reason: values outside $U$ play no role and a Boolean formula on signs is a set of sign vectors
-- source:
--   Gao, Ji, Liu, Quantum Behaviors Are Not Semialgebraic, arXiv:2609.18865v1, Proposition S9, p. 10

import Mathlib
import Definitions.hex_38.hex_ef.Def_QBehNSA_Models
import Definitions.hex_28.hex_0b.Def_QBehNSA_Curve
import Definitions.hex_0c.hex_19.Def_QBehNSA_LocalSet
import Definitions.hex_9d.hex_30.Def_QBehNSA_Semialgebraic

namespace QBehNSA

/-- **Proposition S9 (Failure of semianalyticity at a classical point).** arXiv:2609.18865v1,
Proposition S9, p. 10. The behavior `p₂` is classical local, and every set `C` with
`C_q ⊆ C ⊆ C_qc` fails to be semianalytic at `p₂`: there is no open neighbourhood `U` of `p₂` in
`ℝ⁶⁴` and no finite collection of real analytic functions on `U` whose signs, combined by a finite
Boolean formula, describe `C ∩ U`. -/
theorem proposition_S9 :
    curve 2 ∈ LocalSet (Fin 4) (Fin 4) 2 2 ∧
      ∀ C : Set (Behavior (Fin 4) (Fin 4) 2 2),
        Cq (Fin 4) (Fin 4) 2 2 ⊆ C → C ⊆ Cqc (Fin 4) (Fin 4) → ¬ IsSemianalyticAt C (curve 2) := by sorry

end QBehNSA
