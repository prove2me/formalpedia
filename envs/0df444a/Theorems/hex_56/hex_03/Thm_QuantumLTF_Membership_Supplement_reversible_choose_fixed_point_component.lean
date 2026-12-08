-- Prove2me | Theorems.hex_56.hex_03.Thm_QuantumLTF_Membership_Supplement_reversible_choose_fixed_point_component
-- name    : QuantumLTF.Membership.Supplement.reversible_choose_fixed_point_component
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-08T19:25:57.848288+00:00
-- url     : https://prove2.me/theorems/560396e0-accb-5dbc-a491-40fa5550d473
-- title:
--   Reversible selection of the larger fixed-point component
-- statement:
--   Given fixed-point coordinate arrays and the designated disjoint scratch and output wires, a reversible circuit computes the exact squared-norm comparison and copies the larger array into a fresh output register. Ties choose the first array. The circuit preserves wires outside the accumulator and output, and its size is polynomial in the dimension and component width.
-- source:
--   Implementation auxiliary for finite tomography in Haah et al., https://arxiv.org/abs/2302.14066, Appendix C

import Mathlib
import Definitions.hex_94.hex_b3.Def_QuantumLTF_Membership_fpVal
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
open QAlgorithms QuantumLTF.Membership

theorem QuantumLTF.Membership.Supplement.reversible_choose_fixed_point_component {m n a : ℕ} (f : ℕ)
    (u v : Fin n → Fin (a+1) → Fin m) (one temp : Fin m)
    (p : Fin (2*a+n+2) ↪ Fin m) (anc : Fin (2*a+n+3) ↪ Fin m)
    (dst : Fin (n*(a+1)) ↪ Fin m)
    (hpa : ∀ i j, p i ≠ anc j) (htp : temp ∉ Set.range p) (hta : ∀ j, temp ≠ anc j)
    (hot : one ≠ temp) (hop : one ∉ Set.range p)
    (hut : ∀ i j, u i j ≠ temp) (hvt : ∀ i j, v i j ≠ temp)
    (hup : ∀ i j, u i j ∉ Set.range p) (hvp : ∀ i j, v i j ∉ Set.range p)
    (hpd : ∀ i, dst i ∉ Set.range p)
    (hud : ∀ i j k, u i j ≠ dst k) (hvd : ∀ i j k, v i j ≠ dst k) :
    ∃ C : Circuit gatesRev m,
      C.size ≤ 2*(16*(2*a+n+2)+6)*(n*(a+2)*(a+2)) + 3*(n*(a+1)) ∧
      ∀ z : Qubits m, z one = true → z temp = false →
        (∀ j, z (anc j) = false) → (∀ j, z (p j) = false) → (∀ j, z (dst j) = false) →
        let U : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => fpVal (a+1) f (z ∘ u i))
        let V : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => fpVal (a+1) f (z ∘ v i))
        ∃ z' : Qubits m, act C.unitary (ket z) = ket z' ∧
          (∀ j, j ∉ Set.range p → j ∉ Set.range dst → z' j = z j) ∧
          (WithLp.toLp 2 (fun i => fpVal (a+1) f (fun k => z' (dst (finProdFinEquiv (i,k))))) :
            EuclideanSpace ℝ (Fin n)) = if ‖U‖ < ‖V‖ then V else U := by sorry
