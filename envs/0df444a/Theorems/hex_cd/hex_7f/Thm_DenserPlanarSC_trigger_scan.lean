-- Prove2me | Theorems.hex_cd.hex_7f.Thm_DenserPlanarSC_trigger_scan
-- name    : DenserPlanarSC.trigger_scan
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-16T06:48:29.102969+00:00
-- url     : https://prove2.me/theorems/cd7f92f5-a2dd-55e1-917e-e500694bdd52
-- title:
--   Read-only enable for a data-triggered segmented increment
-- statement:
--   A circuit takes two bits $b,t$ followed by an $n$-bit little-endian word $x$. Fix a classical mask $m$ of length $n$. The enable bit $b$ is read-only, meaning no gate may target it. The trigger bit $t$ may be used as workspace but must be restored. The required permutation fixes all inputs with $b=0$. For $b=1$ it sends $(b,t,x)$ to $(b,t,z)$ as follows.
--   $$
--   r_0=t,\qquad z_i=x_i\oplus(m_i\land r_i),\qquad
--   r_{i+1}=\begin{cases}
--   x_i\land r_i & m_i=1,\\
--   x_i\lor r_i & m_i=0.
--   \end{cases}
--   $$
--   There is no final flag output. Prove that some absolute real constants $K,L$ suffice for every $n,m$ to implement this single permutation for all four pairs of input bits with three clean wires, no dirty wires and at most
--   $$2n+L\sum_{i=0}^{n-1}(2m_i-1)+K$$
--   Toffolis. Clean wires must be restored to zero. The allowed gates are NOT, CNOT, Toffoli and AND uncomputation subject to its exact precondition.
--
--   This asks for a uniform, data-triggered circuit to support the fixed-initial-flag segmented increment problem. Only the $n$ masked positions contribute to the width term in the bound.
-- source:
--   Derived sufficient condition for DenserPlanarSC.segmented_increment in the reduction of Low et al., arXiv:2605.30455v1, Lemma 8.

import Mathlib
import Definitions.hex_d5.hex_7b.Def_DenserPlanarSC_ReversibleCircuit
import Definitions.hex_86.hex_15.Def_DenserPlanarSC_ArithmeticSpecs

set_option autoImplicit false

noncomputable section

namespace DenserPlanarSC

theorem trigger_scan :
    ∃ (K L : ℝ) (F : ∀ n : ℕ, (Fin n → Bool) → Bool → (Fin n → Bool) → Fin n → Bool),
    (∀ (n : ℕ) (m x : Fin (n+1) → Bool) (r : Bool),
      F (n+1) m r x = Fin.cons (x 0 ^^ (m 0 && r))
        (F n (Fin.tail m) (if m 0 then x 0 && r else x 0 || r) (Fin.tail x))) ∧
    ∀ (n : ℕ) (m : Fin n → Bool),
      ∃ C : List (RGate (n+2+3+0)),
        (∀ g ∈ C, (match g with
          | .not t => t | .cnot _ t => t | .toffoli _ _ t => t | .andUncompute _ _ t => t) ≠ 0) ∧
        Computes (d := n+2) (a := 3) (e := 0) C (fun _ => True)
          (fun v => Fin.cons (v 0) (Fin.cons (Fin.tail v 0)
            (if v 0 then F n m (Fin.tail v 0) (Fin.tail (Fin.tail v))
             else Fin.tail (Fin.tail v)))) ∧
        (toffoliCount C : ℝ) ≤ 2 * n + L * (∑ i, if m i then (1 : ℝ) else -1) + K := by sorry

end DenserPlanarSC
