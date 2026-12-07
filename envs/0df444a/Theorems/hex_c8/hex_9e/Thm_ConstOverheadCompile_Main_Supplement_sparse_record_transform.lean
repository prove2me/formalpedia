-- Prove2me | Theorems.hex_c8.hex_9e.Thm_ConstOverheadCompile_Main_Supplement_sparse_record_transform
-- name    : ConstOverheadCompile.Main.Supplement.sparse_record_transform
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-07T18:00:27.764843+00:00
-- url     : https://prove2.me/theorems/c89eb090-7126-521d-a84c-f2e16104f768
-- title:
--   Recursive sparse record transformation by lossless expanders
-- statement:
--   There is an absolute integer K such that for any record widths w and v, context z, sparsity q and fixed marked bit j, a transformation computed independently on each marked record can be lifted from circuits on at most max(1,Kq) slots to circuits on N=6^t slots. The transformation outputs zero on unmarked records. If the small circuits cost at most B gates, the lifted circuit costs at most B+3000000 N (ceil(log2 N)+2+w+v) gates. Correctness holds whenever the input has at most q marked records.
-- source:
--   Weaker Holmgren–Rothblum multiselection: lossless-expander sparse compaction subroutine

import Mathlib
import Definitions.hex_d0.hex_b4.Def_ConstOverheadCompile_Main_Supplement_AppendixModels
open QAlgorithms ConstOverheadCompile.Main.Supplement.AppendixModels

namespace ConstOverheadCompile.Main.Supplement
theorem sparse_record_transform :
    ∃ K : ℕ, 1 ≤ K ∧
    ∀ (q w v z B : ℕ) (j : Fin w) (A : Qubits z → Qubits w → Qubits v),
      (∀ n : ℕ, n ≤ max 1 (K*q) →
        ∃ c : BoolCircuit (z+n*w) (n*v), c.size ≤ B ∧
          ∀ (ctx : Qubits z) (x : Qubits (n*w)),
            (Finset.univ.filter (fun a : Fin n => x (finProdFinEquiv (a,j)))).card ≤ q →
            ∀ (a : Fin n) (k : Fin v),
              c.eval (Fin.addCases ctx x) (finProdFinEquiv (a,k)) =
                if x (finProdFinEquiv (a,j)) then A ctx (fun l => x (finProdFinEquiv (a,l))) k else false) →
      ∀ t : ℕ, ∃ c : BoolCircuit (z+(6^t)*w) ((6^t)*v),
        c.size ≤ B+3000000*(6^t)*(Nat.clog 2 (6^t)+2+w+v) ∧
        ∀ (ctx : Qubits z) (x : Qubits ((6^t)*w)),
          (Finset.univ.filter (fun a : Fin (6^t) => x (finProdFinEquiv (a,j)))).card ≤ q →
          ∀ (a : Fin (6^t)) (k : Fin v),
            c.eval (Fin.addCases ctx x) (finProdFinEquiv (a,k)) =
              if x (finProdFinEquiv (a,j)) then A ctx (fun l => x (finProdFinEquiv (a,l))) k else false := by sorry
end ConstOverheadCompile.Main.Supplement
