-- Prove2me | Theorems.hex_c2.hex_41.Thm_IntrinsicCutCost_proposition_4_2
-- name    : IntrinsicCutCost.proposition_4_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:25.947461+00:00
-- url     : https://prove2.me/theorems/c2410d05-06eb-564b-81c2-ccee6f61c10e
-- title:
--   Proposition 4.2: exact tree resources
-- statement:
--   Partition the data of a stabilizer code (independent commuting signed generators) among the vertices of a finite tree $T$; vertices without data are allowed. Each vertex may apply arbitrary local quantum processing with sufficient local memory, classical communication is free, the only nonlocal resources are $b_e$ Bell pairs on each tree edge $e$, and all other work registers start in product states independent of the input. Exact deterministic syndrome extraction, with the quantum output returned to the original data sites, is possible if and only if
--
--   $$
--   b_e\ge\chi_{U_e}(S)\quad\text{for every edge }e,
--   $$
--
--   where $U_e$ is the data held on one side of $e$. In particular all edge minima are attained simultaneously and the total Bell-pair optimum is $\sum_e\chi_{U_e}(S)$.
--
--   Differences from the source:
--   - reading: the total Bell-pair optimum is Σ_e χ_{U_e}(S) → not a separate clause; reason: it follows from the equivalence applied with b_e = χ_{U_e}(S)
--   - encoding: all other work registers start in product states independently of the input → every ancilla that does not hold a Bell-pair half starts in |0⟩; reason: preparing any product state from |0⟩ is a free local instrument at the vertex and uses no Bell pair
-- source:
--   Chia-Tung Chu, The Intrinsic Cost of Quantum Syndrome Extraction, arXiv:2609.39705v2, Proposition 4.2, eq. (4.3), pp. 22-23; Appendix B.7, pp. 46-47

import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer
import Definitions.hex_60.hex_71.Def_IntrinsicCutCost_Circuit
import Definitions.hex_cf.hex_ce.Def_IntrinsicCutCost_Network

namespace IntrinsicCutCost

open Matrix

/-- Proposition 4.2 (arXiv:2609.39705v2, pp. 22-23, eq. (4.3)): exact tree resources.  The data of
a stabilizer code are partitioned among the vertices of a finite tree (`own`; vertices without
data are allowed); each vertex has arbitrary local processing and sufficient memory, classical
communication is free, the only nonlocal resources are `b_e` Bell pairs on each tree edge `e`,
and all other registers start in `|0⟩`.  Exact deterministic syndrome extraction with the output
at the original data sites is possible iff `b_e ≥ χ_{U_e}(S)` for every edge, `U_e` being the
data on one side of `e`. -/
theorem proposition_4_2 {D P : Type} [Fintype D] [DecidableEq D] [Fintype P] [DecidableEq P]
    (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
    (T : SimpleGraph P) (hT : T.IsTree) (own : D → P) (b : Sym2 P → ℕ) :
    (∃ π : NetProtocol own (some ∅) (Fin C.r → ZMod 2),
        (∀ j, T.Adj (π.bell j).1.1 (π.bell j).2.1) ∧
        (∀ e ∈ T.edgeSet, π.bellOn e = b e) ∧ π.IsExact C) ↔
      ∀ e ∈ T.edgeSet, chi C.space (sideData T own e) ≤ b e := by sorry

end IntrinsicCutCost
