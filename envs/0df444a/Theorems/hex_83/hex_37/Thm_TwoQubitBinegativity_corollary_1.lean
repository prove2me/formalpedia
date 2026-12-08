-- Prove2me | Theorems.hex_83.hex_37.Thm_TwoQubitBinegativity_corollary_1
-- name    : TwoQubitBinegativity.corollary_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:21.501397+00:00
-- url     : https://prove2.me/theorems/8337a0d9-7dec-5afd-93f0-1f649cce5738
-- title:
--   Corollary 1 — for an entangled two-qubit state the positive part of $\sigma^{T_B}$ has rank 3
-- statement:
--   Let $\sigma$ be an entangled two-qubit state (a trace-one positive semidefinite operator on $\mathbb C^2\otimes\mathbb C^2$ that is not a finite convex combination of products of qubit states). Then the positive part $P=(\sigma^{T_B})_+$ of its partial transpose on the second qubit has
--   $$\operatorname{rank}P=3 .$$
--
--   Differences from the source: none.
-- source:
--   S. Ishizaka, Binegativity and geometry of entangled states in two qubits, arXiv:quant-ph/0308056v3, Corollary 1, p. 3

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_e3.hex_b0.Def_QAlgorithms_Defs_BipartiteSeparability
import Definitions.hex_46.hex_5b.Def_QAlgorithms_Papers_Independent_Dependency50_P32
import Definitions.hex_86.hex_03.Def_TwoQubitBinegativity_PositivePart

open QAlgorithms (IsDensityMatrix)
open QAlgorithms.Entanglement (IsSeparableDensity)
open QAlgorithms.Papers.Independent.Dependency50.P32 (partialTranspose)

open scoped Matrix ComplexOrder

namespace TwoQubitBinegativity

/-- **Corollary 1** (arXiv:quant-ph/0308056v3, p. 3). For every entangled two-qubit state `σ`
(trace-one positive semidefinite on `ℂ² ⊗ ℂ²`, not a finite convex combination of products of
qubit density matrices), the positive part `P = (σ^{T_B})₊` of its partial transpose on the
second qubit has rank exactly `3`. -/
theorem corollary_1 (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hσ : IsDensityMatrix σ)
    (hent : ¬ IsSeparableDensity σ) :
    (posPart (partialTranspose σ)).rank = 3 := by sorry

end TwoQubitBinegativity
