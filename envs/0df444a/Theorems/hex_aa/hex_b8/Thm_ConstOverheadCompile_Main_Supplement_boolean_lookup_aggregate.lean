-- Prove2me | Theorems.hex_aa.hex_b8.Thm_ConstOverheadCompile_Main_Supplement_boolean_lookup_aggregate
-- name    : ConstOverheadCompile.Main.Supplement.boolean_lookup_aggregate
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-07T18:14:13.155457+00:00
-- url     : https://prove2.me/theorems/aab85792-f159-54cc-b735-9a1747e82fab
-- title:
--   Batched Boolean lookup and associative aggregation
-- statement:
--   Given m labels and q query keys of k bits each, with v-bit values attached to queries, there is a Boolean circuit returning for every label the coordinatewise aggregate of query values with that label. The aggregation is any associative commutative Boolean operation with identity false. Its size is O((m+q)(k+v+log(m+q))log(m+q)), with an explicit universal constant and exact bound in the Lean statement. Records may repeat. The result retains the original label order.
-- source:
--   Weaker Holmgren–Rothblum multiselection: lossless-expander sparse compaction subroutine

import Mathlib
import Definitions.hex_d0.hex_b4.Def_ConstOverheadCompile_Main_Supplement_AppendixModels
open QAlgorithms ConstOverheadCompile.Main.Supplement.AppendixModels

namespace ConstOverheadCompile.Main.Supplement
theorem boolean_lookup_aggregate :
  ∃ K : ℕ, 1 ≤ K ∧
  ∀ (m q k v : ℕ) (op : Bool → Bool → Bool)
    [Std.Commutative op] [Std.Associative op], (∀ b, op b false = b) →
  ∃ c : BoolCircuit ((q*k+q*v)+m*k) (m*v),
    c.size ≤ m*v+(m+q)*Nat.clog 2 (m+q) +
      K*(12*k+1+8*(Nat.clog 2 (m+q)+(k+v)))*(m+q)*Nat.clog 2 (m+q) +
      2*(1+6*k+20*v)*(m+q) +
      K*(12*Nat.clog 2 (m+q)+1+8*(Nat.clog 2 (m+q)+v))*(m+q)*Nat.clog 2 (m+q) ∧
    ∀ (query : Qubits (q*k)) (vals : Qubits (q*v)) (labels : Qubits (m*k)) (a : Fin m) (j : Fin v),
      c.eval (Fin.addCases (Fin.addCases query vals) labels) (finProdFinEquiv (a,j)) =
      (Finset.univ.filter (fun b : Fin q =>
        (∑ l : Fin k, if query (finProdFinEquiv (b,l)) then 2^(k-1-l.val) else 0 : ℕ) =
        (∑ l : Fin k, if labels (finProdFinEquiv (a,l)) then 2^(k-1-l.val) else 0 : ℕ))).fold op false
          (fun b => vals (finProdFinEquiv (b,j))) := by sorry
end ConstOverheadCompile.Main.Supplement
