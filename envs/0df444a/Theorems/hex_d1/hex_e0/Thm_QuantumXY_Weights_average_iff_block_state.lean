-- Prove2me | Theorems.hex_d1.hex_e0.Thm_QuantumXY_Weights_average_iff_block_state
-- name    : QuantumXY.Weights.average_iff_block_state
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T19:39:20.057235+00:00
-- url     : https://prove2.me/theorems/d1e03c9f-d4bf-505d-8250-7cfc2c46a6ba
-- title:
--   Equivalence of the finite-average and single-state XY existence guarantees
-- statement:
--   Let $W$ be any symmetric nonnegative weight matrix with zero diagonal on a finite set $V$ of size $n$. Write $E_W$ for the energy of $\tfrac12\sum_{i,j}w_{ij}(I-X_iX_j-Y_iY_j)$. A block state is a product of unit states on disjoint singletons and pairs covering $V$. Put $K=10^{20}(n+1)$, $m=(2K^2+1)^2$ and $d=1+\lfloor\log_2(4Km)\rfloor$. Write $\Omega$ for all choices of a $d$-bit word at each vertex and one additional $24$-bit word.
--
--   The following two existence statements are equivalent.
--
--   **Finite average.** There exists a function $f$ assigning a unit block state to each $\omega\in\Omega$ such that for every unit state $\psi$,
--   $$
--   \frac{1}{2^{nd+24}}\sum_{\omega\in\Omega} E_W(f(\omega))
--   \ \ge\ \frac{745}{1000}E_W(\psi).
--   $$
--
--   **Single state.** There exists a unit block state $\phi$ such that for every unit state $\psi$,
--   $$
--   E_W(\phi)\ \ge\ \frac{745}{1000}E_W(\psi).
--   $$
--
--   The forward direction formalizes the extraction step in [Galatan, v2, §8.5, A single block state](https://doi.org/10.5281/zenodo.25395811). The converse uses a constant function. This equivalence concerns existence alone. It leaves open how to find a suitable state efficiently and does not by itself establish either guarantee.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY.lean#L630-L649

import Definitions.hex_d7.hex_b1.Def_QuantumXYModel
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity

open QuantumXY QuantumXY.Qubit QuantumXY.Weights

theorem QuantumXY.Weights.average_iff_block_state {V : Type*} [Fintype V] [DecidableEq V] (W : Weights V) :
    (∃ f : (V → Grid.Letter V) → Dyadic.Word 24 → State V,
       (∀ x w, ‖f x w‖ = 1 ∧ BlockProduct (f x w)) ∧
       ∀ ψ : State V, ‖ψ‖ = 1 →
         (745:ℝ)/1000 * W.energy ψ ≤
           (∑ x, ∑ w, W.energy (f x w)) / (2:ℝ)^(Fintype.card V * Grid.depth V + 24)) ↔
    (∃ φ : State V, ‖φ‖ = 1 ∧ BlockProduct φ ∧
       ∀ ψ : State V, ‖ψ‖ = 1 → (745:ℝ)/1000 * W.energy ψ ≤ W.energy φ) := by sorry
