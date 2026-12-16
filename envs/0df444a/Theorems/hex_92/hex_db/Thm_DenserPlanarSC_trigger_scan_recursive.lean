-- Prove2me | Theorems.hex_92.hex_db.Thm_DenserPlanarSC_trigger_scan_recursive
-- name    : DenserPlanarSC.trigger_scan_recursive
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T08:54:15.585874+00:00
-- url     : https://prove2.me/theorems/92db77ff-8f31-5384-a4d5-0bbdfca2bee9
-- title:
--   Recursive carry recomputation for a logarithmic-workspace segmented increment
-- statement:
--   Consider the data-triggered segmented increment on a binary mask $m$ of length $n$. The data wires are the read-only enable $b$, the trigger $t$ and the word $x_0,\ldots,x_{n-1}$, in this order. Set $r_0=t$ and define
--   $$z_i=x_i\oplus(m_i\land r_i),\qquad
--   r_{i+1}=\begin{cases}x_i\land r_i & m_i=1,\\ x_i\lor r_i & m_i=0.\end{cases}$$
--   The circuit fixes $b,t$ and returns $z$ if enabled, or the input word otherwise. No gate may target $b$.
--
--   Let $j$ be the zero-based last selected position and let $k$ be a nonnegative integer with $j<2^k$. Prove that this permutation has a circuit using $k$ clean wires, no dirty wires, and at most
--   $$\left\lfloor(3^k+1)/2\right\rfloor$$
--   Toffolis. Restore the clean wires. The allowed gates are NOT, CNOT, Toffoli and AND uncomputation with the exact AND precondition. Only Toffolis count.
--
--   This tradeoff permits logarithmic workspace and covers every nonempty mask supported in the first eight positions with three clean wires.
-- source:
--   Derived workspace tradeoff for DenserPlanarSC.trigger_scan, extending the flag method of DenserPlanarSC.trigger_scan_checkpoints in the study of Low et al., arXiv:2605.30455v1, Appendix E.1, Lemma 8.

import Mathlib
import Definitions.hex_d5.hex_7b.Def_DenserPlanarSC_ReversibleCircuit
import Definitions.hex_86.hex_15.Def_DenserPlanarSC_ArithmeticSpecs

set_option autoImplicit false

noncomputable section

namespace DenserPlanarSC
theorem trigger_scan_recursive :
    ∃ F : ∀ n : ℕ, (Fin n → Bool) → Bool → (Fin n → Bool) → Fin n → Bool,
    (∀ (n : ℕ) (m x : Fin (n+1) → Bool) (r : Bool),
      F (n+1) m r x = Fin.cons (x 0 ^^ (m 0 && r))
        (F n (Fin.tail m) (if m 0 then x 0 && r else x 0 || r) (Fin.tail x))) ∧
    ∀ (n k : ℕ) (m : Fin n → Bool) (j : Fin n), m j = true →
    (∀ i : Fin n, j.val+1 ≤ i.val → m i = false) → j.val < 2^k →
    ∃ C : List (RGate (n+2+k+0)),
      (∀ g ∈ C, (match g with
        | .not t => t | .cnot _ t => t | .toffoli _ _ t => t | .andUncompute _ _ t => t) ≠ 0) ∧
      Computes (d := n+2) (a := k) (e := 0) C (fun _ => True)
        (fun v => Fin.cons (v 0) (Fin.cons (Fin.tail v 0)
          (if v 0 then F n m (Fin.tail v 0) (Fin.tail (Fin.tail v))
           else Fin.tail (Fin.tail v)))) ∧
      toffoliCount C ≤ (3^k+1)/2 := by sorry
end DenserPlanarSC
