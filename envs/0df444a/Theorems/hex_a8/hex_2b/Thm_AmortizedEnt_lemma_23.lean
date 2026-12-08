-- Prove2me | Theorems.hex_a8.hex_2b.Thm_AmortizedEnt_lemma_23
-- name    : AmortizedEnt.lemma_23
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:11:36.175682+00:00
-- url     : https://prove2.me/theorems/a82bd81a-9666-595c-aa75-46123e7ca356
-- title:
--   Lemma 23 — $E(A;BC)\le E(A;B)+I(AB;C)\le E(A;B)+2\log_2|C|$ for $E_R$ and $R$
-- statement:
--   Let $E$ be either the relative entropy of entanglement $E_R$ or the Rains relative entropy $R$. For every state $\rho_{ABC}$,
--   $$E(A;BC)_\rho\le E(A;B)_\rho+I(AB;C)_\rho\le E(A;B)_\rho+2\log_2|C|,$$
--   where $E(A;B)_\rho$ is evaluated on $\rho_{AB}=\operatorname{Tr}_C\rho_{ABC}$ and $I(AB;C)=H(AB)+H(C)-H(ABC)$ in bits.
--
--   Differences from the source:
--   - encoding: "E refers to either E_R or R" → a hypothesis E = relEntEnt ∨ E = rains; reason: one statement covering both measures
--   - encoding: values in [0, +∞] (entanglement quantities, capacities) → EReal; reason: Lean convention; the same values
-- source:
--   E. Kaur, M. M. Wilde, Amortized entanglement of a quantum channel and approximately teleportation-simulable channels, arXiv:1707.07721v3, Lemma 23, p. 27 (PDF p. 27)

import Mathlib
import Definitions.hex_3c.hex_bf.Def_AmortizedEnt_EntMeasure

open Matrix
open scoped Kronecker ComplexOrder

namespace AmortizedEnt

/-- **Lemma 23** (arXiv:1707.07721v3, p. 27, Eqs. (A.1)–(A.2)). For `E` the relative entropy of
entanglement or the Rains relative entropy and a state `ρ_{ABC}` (cut `A : BC`),
`E(A;BC)_ρ ≤ E(A;B)_ρ + I(AB;C)_ρ ≤ E(A;B)_ρ + 2 log₂|C|`, with `ρ_{AB} = Tr_C ρ_{ABC}`. -/
theorem lemma_23 {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (E : BipFun) (hE : E = relEntEnt ∨ E = rains)
    (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    E.val ρ ≤ E.val (WildeQIT.partialTraceRight (assocL ρ)) + (mutualInfo (assocL ρ) : EReal) ∧
    E.val ρ ≤ E.val (WildeQIT.partialTraceRight (assocL ρ)) +
      ((2 * Real.logb 2 (Fintype.card C) : ℝ) : EReal) := by sorry

end AmortizedEnt
