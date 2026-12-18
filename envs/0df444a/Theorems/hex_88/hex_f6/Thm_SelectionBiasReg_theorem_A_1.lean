-- Prove2me | Theorems.hex_88.hex_f6.Thm_SelectionBiasReg_theorem_A_1
-- name    : SelectionBiasReg.theorem_A_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:42.153088+00:00
-- url     : https://prove2.me/theorems/88f6493c-1c66-5f70-8084-29a374863667
-- title:
--   Theorem A.1 — Condition 3 characterizes identifiability of every selector
-- statement:
--   Fix concept classes $(F,S,D,Q)$ whose noise distributions have densities. Every selector $s^\star\in S$ is identifiable from censored data (Definition 11) if and only if $(F,S,D,Q)$ satisfies Condition 3. Both directions are stated.
--
--   Differences from the source:
--   - generalization: all distributions in $D$ have a density → covariate laws are arbitrary probability measures; reason: the proof never uses a density of $D$; the theorem specializes to the paper's classes
--   - encoding: noise distributions with Lebesgue densities → tuples carry the density $q$ and the law $q\cdot\nu$; reason: the standing hypothesis of the paper's conditions; same instances
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Theorem A.1, p. 49

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_a5.hex_49.Def_SelectionBiasReg_Identification

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Theorem A.1 (Characterization of `s⋆`)** (Kher, Lee, Mehrotra and Zampetakis,
arXiv:2609.38608v1, Theorem A.1, p. 49). Fix concept classes `(F, S, D, Q)` whose noise
distributions have densities. Then every selector `s⋆ ∈ S` is identifiable from censored data
(Definition 11) if and only if `(F, S, D, Q)` satisfies Condition 3.

**Formalization Note.** Both directions are stated. The classes satisfy the standing assumptions
of Definition 4, with every noise law given by a Lebesgue density. The paper also assumes that the
distributions in `D` have a density; its proof never uses that, and the theorem is stated for all
probability measures in `D` (a generalization). -/
theorem theorem_A_1 {X : Type*} [MeasurableSpace X] (F : Set (X → ℝ)) (S : Set (X → ℝ → ℝ))
    (D : Set (Measure X)) (Q : Set (ℝ → ℝ)) (hcl : ClassesWF F S D Q) :
    SelectorIdentifiable F S D Q ↔ Condition3 F S D Q := by sorry

end SelectionBiasReg
