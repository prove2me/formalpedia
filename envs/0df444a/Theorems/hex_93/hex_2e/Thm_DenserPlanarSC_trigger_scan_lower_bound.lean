-- Prove2me | Theorems.hex_93.hex_2e.Thm_DenserPlanarSC_trigger_scan_lower_bound
-- name    : DenserPlanarSC.trigger_scan_lower_bound
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T08:07:04.351854+00:00
-- url     : https://prove2.me/theorems/932e9092-270b-5e46-aefe-d030eb6acb0d
-- title:
--   Toffoli lower bound and coefficient constraints for data-triggered segmented increment
-- statement:
--   Consider a data-triggered segmented increment on an $n$-bit word $x$, a trigger $t$ and an enable $b$, in wire order $(b,t,x_0,\dots,x_{n-1})$. A fixed binary mask $m$ specifies the selected positions. Set $r_0=t$ and, for each position, let
--   $$z_i=x_i\oplus(m_i\land r_i),\qquad
--   r_{i+1}=\begin{cases}x_i\land r_i & m_i=1,\\ x_i\lor r_i & m_i=0.\end{cases}$$
--   The circuit fixes $b,t$ and returns $z$ if enabled, or the original word otherwise. It must be correct on every input. Allow arbitrary numbers of clean and dirty wires, returned to their initial states. Gates are NOT, CNOT, Toffoli and AND uncomputation with the exact AND precondition. Only Toffoli gates are counted. The enable may be modified temporarily.
--
--   Prove the following two necessary bounds on the Toffoli count $T$.
--
--   1. For every selected zero-based position $j$, every such implementation satisfies $T\ge j+1$.
--   2. If fixed reals $K,L$ allow implementations for every width and mask with
--   $$T\le 2n+L\sum_{i=0}^{n-1}(2m_i-1)+K,$$
--   then $-1\le L\le1$.
--
--   These bounds constrain the possible coefficients in the three-clean-wire trigger scan even when additional workspace is allowed.
-- source:
--   Derived necessary bounds for DenserPlanarSC.trigger_scan in the arithmetic investigation of Low et al., arXiv:2605.30455v1, Appendix E.1, Lemma 8.

import Mathlib
import Definitions.hex_d5.hex_7b.Def_DenserPlanarSC_ReversibleCircuit
import Definitions.hex_86.hex_15.Def_DenserPlanarSC_ArithmeticSpecs

set_option autoImplicit false

noncomputable section

namespace DenserPlanarSC
theorem trigger_scan_lower_bound
    (F : ∀ n : ℕ, (Fin n → Bool) → Bool → (Fin n → Bool) → Fin n → Bool)
    (law : ∀ (n : ℕ) (m x : Fin (n+1) → Bool) (r : Bool),
      F (n+1) m r x = Fin.cons (x 0 ^^ (m 0 && r))
        (F n (Fin.tail m) (if m 0 then x 0 && r else x 0 || r) (Fin.tail x))) :
    (∀ (n : ℕ) (m : Fin n → Bool) (j : Fin n), m j = true →
      ∀ (a e : ℕ) (C : List (RGate (n+2+a+e))),
        Computes (d := n+2) (a := a) (e := e) C (fun _ => True)
          (fun v => Fin.cons (v 0) (Fin.cons (Fin.tail v 0)
            (if v 0 then F n m (Fin.tail v 0) (Fin.tail (Fin.tail v))
             else Fin.tail (Fin.tail v)))) →
        j.val + 1 ≤ toffoliCount C) ∧
    (∀ K L : ℝ, (∀ (n : ℕ) (m : Fin n → Bool),
      ∃ (a e : ℕ) (C : List (RGate (n+2+a+e))),
        Computes (d := n+2) (a := a) (e := e) C (fun _ => True)
          (fun v => Fin.cons (v 0) (Fin.cons (Fin.tail v 0)
            (if v 0 then F n m (Fin.tail v 0) (Fin.tail (Fin.tail v))
             else Fin.tail (Fin.tail v)))) ∧
        (toffoliCount C : ℝ) ≤ 2 * n + L * (∑ i, if m i then (1 : ℝ) else -1) + K) →
      -1 ≤ L ∧ L ≤ 1) := by sorry
end DenserPlanarSC
