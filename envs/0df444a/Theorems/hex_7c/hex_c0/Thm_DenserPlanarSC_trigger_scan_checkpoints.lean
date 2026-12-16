-- Prove2me | Theorems.hex_7c.hex_c0.Thm_DenserPlanarSC_trigger_scan_checkpoints
-- name    : DenserPlanarSC.trigger_scan_checkpoints
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T08:23:51.87349+00:00
-- url     : https://prove2.me/theorems/7cc0e084-8448-56a6-b85e-eaed9c29e56b
-- title:
--   Reusing clean flag wires in a data-triggered segmented increment
-- statement:
--   Consider the data-triggered segmented increment on a binary mask $m$ of length $n$. The data wires are the read-only enable $b$, the trigger $t$ and the word $x_0,\ldots,x_{n-1}$, in this order. Set $r_0=t$ and define
--   $$z_i=x_i\oplus(m_i\land r_i),\qquad
--   r_{i+1}=\begin{cases}x_i\land r_i & m_i=1,\\ x_i\lor r_i & m_i=0.\end{cases}$$
--   The circuit fixes $b,t$ and returns $z$ if enabled, or the input word otherwise. No gate may target $b$.
--
--   Let $0\le d\le n$ and assume $m_i=0$ for every $i\ge d$. Prove that for any nonnegative integer $k$ satisfying
--   $$2d\le k(k+1),$$
--   the permutation admits a circuit with $k$ clean wires, no dirty wires and Toffoli count
--   $$T\le 2d-\min(d,k).$$
--   Clean wires must be restored. Allowed gates are NOT, CNOT, Toffoli and AND uncomputation with the exact AND precondition. Only Toffolis count.
--
--   This gives a workspace bound growing as the square root of the active prefix length and covers every mask supported in the first six positions with three clean wires.
-- source:
--   Derived workspace tradeoff for DenserPlanarSC.trigger_scan, extending the flag method of DenserPlanarSC.trigger_scan_ripple in the study of Low et al., arXiv:2605.30455v1, Appendix E.1, Lemma 8.

import Mathlib
import Definitions.hex_d5.hex_7b.Def_DenserPlanarSC_ReversibleCircuit
import Definitions.hex_86.hex_15.Def_DenserPlanarSC_ArithmeticSpecs

set_option autoImplicit false

noncomputable section

namespace DenserPlanarSC
theorem trigger_scan_checkpoints :
    ∃ F : ∀ n : ℕ, (Fin n → Bool) → Bool → (Fin n → Bool) → Fin n → Bool,
    (∀ (n : ℕ) (m x : Fin (n+1) → Bool) (r : Bool),
      F (n+1) m r x = Fin.cons (x 0 ^^ (m 0 && r))
        (F n (Fin.tail m) (if m 0 then x 0 && r else x 0 || r) (Fin.tail x))) ∧
    ∀ (n k d : ℕ) (m : Fin n → Bool), d ≤ n →
    (∀ i : Fin n, d ≤ i.val → m i = false) → 2*d ≤ k*(k+1) →
    ∃ C : List (RGate (n+2+k+0)),
      (∀ g ∈ C, (match g with
        | .not t => t | .cnot _ t => t | .toffoli _ _ t => t | .andUncompute _ _ t => t) ≠ 0) ∧
      Computes (d := n+2) (a := k) (e := 0) C (fun _ => True)
        (fun v => Fin.cons (v 0) (Fin.cons (Fin.tail v 0)
          (if v 0 then F n m (Fin.tail v 0) (Fin.tail (Fin.tail v))
           else Fin.tail (Fin.tail v)))) ∧
      toffoliCount C ≤ 2*d - min d k := by sorry
end DenserPlanarSC
