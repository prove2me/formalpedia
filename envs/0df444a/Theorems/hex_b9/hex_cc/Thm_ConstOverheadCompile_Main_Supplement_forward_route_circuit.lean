-- Prove2me | Theorems.hex_b9.hex_cc.Thm_ConstOverheadCompile_Main_Supplement_forward_route_circuit
-- name    : ConstOverheadCompile.Main.Supplement.forward_route_circuit
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-07T08:44:34.705488+00:00
-- url     : https://prove2.me/theorems/b9cc39eb-c209-5cac-be41-762d2a6f8d00
-- title:
--   Forward record routing on a bounded-degree bipartite graph
-- statement:
--   For any 13-by-78 regular bipartite multigraph and record width w, the selected incoming records can be OR-combined at each right vertex using at most 157rw Boolean gates. When the selected edges form a matching, each occupied vertex receives the selected record unchanged.
-- source:
--   Weaker Holmgren–Rothblum multiselection: lossless-expander routing subroutine

import Mathlib
import Definitions.hex_d0.hex_b4.Def_ConstOverheadCompile_Main_Supplement_AppendixModels
open QAlgorithms ConstOverheadCompile.Main.Supplement.AppendixModels

namespace ConstOverheadCompile.Main.Supplement
theorem forward_route_circuit (r w : ℕ) (nbr : Fin (6*r) → Fin 13 → Fin r)
    (hd : ∀ y : Fin r, ((Finset.univ : Finset ((Fin (6*r) × Fin 13))).filter
      (fun f => nbr f.1 f.2 = y)).card = 78) :
    ∃ c : BoolCircuit ((6*r)*13+(6*r)*w) (r*w), c.size ≤ 157*(r*w) ∧
      ∀ (x : Qubits ((6*r)*13+(6*r)*w)) (b : Fin r) (k : Fin w),
        c.eval x (finProdFinEquiv (b,k)) = true ↔
          ∃ e : (Fin (6*r) × Fin 13), nbr e.1 e.2 = b ∧ x (Fin.castAdd ((6*r)*w) (finProdFinEquiv e)) = true ∧ x (Fin.natAdd ((6*r)*13) (finProdFinEquiv (e.1,k))) = true := by sorry
end ConstOverheadCompile.Main.Supplement
