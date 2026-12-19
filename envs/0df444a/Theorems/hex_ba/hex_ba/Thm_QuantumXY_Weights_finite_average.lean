-- Prove2me | Theorems.hex_ba.hex_ba.Thm_QuantumXY_Weights_finite_average
-- name    : QuantumXY.Weights.finite_average
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T19:53:12.150327+00:00
-- url     : https://prove2.me/theorems/baba8cad-8887-5976-af98-79d1f417ab38
-- title:
--   The $0.745$ fair-bit energy guarantee for the weighted quantum XY model
-- statement:
--   Let $W$ be any symmetric nonnegative weight matrix with zero diagonal on a finite set $V$ of size $n$. Write $E_W$ for the energy of $\tfrac12\sum_{i,j}w_{ij}(I-X_iX_j-Y_iY_j)$. A block state is a product of unit states on disjoint singletons and pairs covering $V$. Put $K=10^{20}(n+1)$, $m=(2K^2+1)^2$ and $d=1+\lfloor\log_2(4Km)\rfloor$. Write $\Omega$ for all choices of a $d$-bit word at each vertex and one additional $24$-bit word.
--
--   There exists a function $f$ assigning a unit block state to each $\omega\in\Omega$ such that for every unit state $\psi$,
--   $$
--   \frac{1}{2^{nd+24}}\sum_{\omega\in\Omega} E_W(f(\omega))
--   \ \ge\ \frac{745}{1000}E_W(\psi).
--   $$
--
--   The function must work simultaneously for all comparison states, including entangled states with no block restriction. The graph may be empty or have total weight zero. This is the finite-average consequence of [Galatan, v2, Theorem 1](https://doi.org/10.5281/zenodo.25395811). The statement quantifies over functions and makes no running-time claim. The original complete Lean 4.36.0 proof is linked in the source field.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY.lean#L612-L628

import Definitions.hex_d7.hex_b1.Def_QuantumXYModel

open QuantumXY QuantumXY.Qubit

theorem QuantumXY.Weights.finite_average {V : Type*} [Fintype V] [DecidableEq V] (W : Weights V) :
    ∃ f : (V → Grid.Letter V) → Dyadic.Word 24 → State V,
      (∀ x w, ‖f x w‖ = 1 ∧ BlockProduct (f x w)) ∧
      ∀ ψ : State V, ‖ψ‖ = 1 →
        (745:ℝ)/1000 * W.energy ψ ≤
          (∑ x, ∑ w, W.energy (f x w)) / (2:ℝ)^(Fintype.card V * Grid.depth V + 24) := by sorry
