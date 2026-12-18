-- Prove2me | Theorems.hex_b7.hex_5a.Thm_FermiLindbladLearn_proposition_5_8
-- name    : FermiLindbladLearn.proposition_5_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:15.328675+00:00
-- url     : https://prove2.me/theorems/b75a7c75-4f9a-585a-80aa-bc3efa2b404f
-- title:
--   Proposition 5.8 — pair-marker calibration $s_{ij}=b_i+b_j$ and the triplet formulas (57)–(59)
-- statement:
--   Let $\mathcal L\in\mathbb L_k$ with its fixed witness decomposition, and marker Majoranas $\eta_i$ on distinct marker modes $x_i$, $X_i=\{x_i\}$; $b_i$ (54), $O_{ij}=i\eta_i\eta_j$, $s_{ij}=2^{-m}\mathrm{tr}[O_{ij}\mathcal L(O_{ij})]$ (55). (56) If $X_i$ and $X_j$ are termwise separated, then $s_{ij}=b_i+b_j$. Hence, for three pairwise termwise-separated markers, $b_1=\tfrac12(s_{12}+s_{13}-s_{23})$, $b_2=\tfrac12(s_{12}+s_{23}-s_{13})$, $b_3=\tfrac12(s_{13}+s_{23}-s_{12})$ (57)–(59).
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
--   - encoding: $b_i=2^{-|Y_i|}\mathrm{tr}_{Y_i}[\eta_i\mathcal K_i^{\langle1\rangle}(\eta_i)]$ → $2^{-m}\mathrm{tr}[\eta_i\mathcal K_i^{\langle1\rangle}(\eta_i)]$ on the full $m$-mode algebra; reason: the operator is supported on $Y_i$, and the normalized traces of $A_{Y_i}$ and of the full algebra agree on it; same value
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Proposition 5.8, p. 17

import Mathlib
import Definitions.hex_a1.hex_66.Def_FermiLindbladLearn_Generator

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

/-- Proposition 5.8 (Pair-marker calibration identity), arXiv:2610.00448v1, p. 17. Let `L ∈ L_k`
with its fixed witness decomposition, and marker Majoranas `η_i = γ_{a_i}` on distinct marker
modes `x_i`, `X_i = {x_i}`. (56) If `X_i` and `X_j` are termwise separated, then
`s_ij = b_i + b_j`. (57)–(59) Hence, for three pairwise termwise-separated markers,
`b₁ = ½(s₁₂ + s₁₃ − s₂₃)`, `b₂ = ½(s₁₂ + s₂₃ − s₁₃)`, `b₃ = ½(s₁₃ + s₂₃ − s₁₂)`. -/
theorem proposition_5_8 {m k : ℕ} (D : Decomp m) (hD : IsWitness k D) :
    (∀ a b : Fin (2 * m), modeOf a ≠ modeOf b → TermwiseSep D {modeOf a} {modeOf b} →
      sPair (gen D) a b = bMarker D a + bMarker D b) ∧
    ∀ a : Fin 3 → Fin (2 * m), Function.Injective (fun i => modeOf (a i)) →
      (∀ i j : Fin 3, i ≠ j → TermwiseSep D {modeOf (a i)} {modeOf (a j)}) →
      bMarker D (a 0) = (sPair (gen D) (a 0) (a 1) + sPair (gen D) (a 0) (a 2) -
          sPair (gen D) (a 1) (a 2)) / 2 ∧
      bMarker D (a 1) = (sPair (gen D) (a 0) (a 1) + sPair (gen D) (a 1) (a 2) -
          sPair (gen D) (a 0) (a 2)) / 2 ∧
      bMarker D (a 2) = (sPair (gen D) (a 0) (a 2) + sPair (gen D) (a 1) (a 2) -
          sPair (gen D) (a 0) (a 1)) / 2 := by sorry

end FermiLindbladLearn
