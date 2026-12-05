-- Prove2me | Theorems.hex_c3.hex_89.Thm_TrulySubcubicAPSP_Corollary_m_cor_prunedpoints_Hyp
-- name    : TrulySubcubicAPSP.Corollary_m_cor_prunedpoints_Hyp
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-05T07:29:25.128254+00:00
-- url     : https://prove2.me/theorems/c3891e09-e3cb-5fa3-bdca-85d0a916c2a1
-- title:
--   Corollary m:cor:prunedpoints — the H(2/25, 0.0765) pruned matrix interface
-- statement:
--   Paper v2, Definition c:hyp and Corollary m:cor:prunedpoints, in the explicit regime $D^{25}\le N^2$: for every polynomial entry bound nu, one deterministic word-RAM program, width constant and constant c compute, for all $2\le D$ with $D^{25}\le N^2$ and every set $W$ of at most $N^2/\sqrt D$ positions, the entries $(XY)[a,b]=\sum_k X[a,k]Y[k,b]$ of an $N\times D$ by $D\times N$ integer product within $cN^2/D^{0.0765}$ steps. This is $\mathsf H(2/25,0.0765)$, certified by the pruned-encoding point $(12.5,11.0057,0.056013)$ with $\varepsilon\gamma=0.00612$; it replaces version 1's $\mathsf H(1/14,0.077)$ and is the matrix engine of the improved APSP bound.
-- source:
--   https://github.com/Majdoddin/formal-math/blob/56c598548d70c7eed7d0e9082d148114cab50966/papers/thin-matrix-products-v2/main.tex, Definition c:hyp, Section m:sec:pruned, Corollary m:cor:prunedpoints

import Mathlib
import Definitions.hex_cc.hex_20.Def_TrulySubcubicAPSP_Problems

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem TrulySubcubicAPSP.Corollary_m_cor_prunedpoints_Hyp :
    ∀ ν : Nat, ∃ (P : List Instr) (b c : Nat),
      ∀ (N D : Nat), 2 ≤ D → D ^ 25 ≤ N ^ 2 →
      ∀ (X : Fin N → Fin D → Int) (Y : Fin D → Fin N → Int)
        (W : List (Fin N × Fin N)),
        W.length ≤ N ^ 2 / Nat.sqrt D →
        (∀ i : Fin N, ∀ j : Fin D, (X i j).natAbs ≤ N ^ ν) →
        (∀ j : Fin D, ∀ i : Fin N, (Y j i).natAbs ≤ N ^ ν) →
        ∀ word ≥ b * (Nat.log2 N + 1),
          ∃ t : Nat, (t : ℝ) ≤ (c : ℝ) * (N : ℝ) ^ 2 / (D : ℝ) ^ (0.0765 : ℝ) ∧
            ∃ m : Int → BitVec word,
              let input : List Int :=
                (D : Int) ::
                  ((List.ofFn fun i : Fin N => List.ofFn fun j : Fin D => X i j).flatten ++
                   (List.ofFn fun j : Fin D => List.ofFn fun i : Fin N => Y j i).flatten ++
                   W.flatMap (fun p => [(p.1.val : Int), (p.2.val : Int)]))
              exec P t 0 (loadWords word ((N : Int) :: input)) = some (true, m) ∧
              ∀ p : Fin W.length,
                (m (1 + input.length + p.val : Nat)).toInt =
                  ∑ k : Fin D, X (W.get p).1 k * Y k (W.get p).2 := by
  sorry
