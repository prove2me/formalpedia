-- Prove2me | Theorems.hex_7f.hex_b1.Thm_QuantumLTF_Membership_Supplement_compile_allocated_pre_orientation_amplitudes
-- name    : QuantumLTF.Membership.Supplement.compile_allocated_pre_orientation_amplitudes
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T00:48:58.835289+00:00
-- url     : https://prove2.me/theorems/7fb19e27-149b-510b-ae4e-bc99d8b6a17a
-- title:
--   Exact pre-orientation amplitudes on the allocated physical register
-- statement:
--   Place the coherent finite tomography selection, reversible output decoder, fixed-point component selector, and three forward quantum-example preparations on the supplied direction-copy register and fresh workspace. Under the physical wire split into the canonical orientation register and its complement, the resulting pure-state amplitude is zero unless the orientation data equals the selected estimate of the retained transcript. In the nonzero case it factors into the spectator amplitude and the three example amplitudes. The squared spectator amplitudes push forward to the exact finite tomography transcript law. The placement preserves the stated gate and query bounds.
-- source:
--   Krivcenko, Nguyen and de Wolf, https://arxiv.org/html/2609.40331v3, Theorems 5.6 and 5.8, physical finite-circuit construction

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_6f.hex_de.Def_QuantumLTF_Membership_readFp
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_97.hex_23.Def_QuantumLTF_Membership_Supplement_ForwardOnly
import Definitions.hex_83.hex_19.Def_QuantumLTF_Membership_Supplement_dirTensorPow
import Definitions.hex_e2.hex_b0.Def_QuantumLTF_Membership_Supplement_padDensity
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_79.hex_81.Def_Section5Verified_Section5OrientationLayout
import Definitions.hex_f1.hex_a6.Def_Section5Verified_Section5MixedQEXMeasurement
set_option autoImplicit false
open Matrix QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement
open Section5OrientationLayout

open Classical in
theorem QuantumLTF.Membership.Supplement.compile_allocated_pre_orientation_amplitudes
    (C : ℝ) (hC : 0 < C) (k : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ K' : ℕ,
      ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ K q s : ℕ, n ≤ 2^s → (2:ℝ)^40 * (n:ℝ)^2 ≤ (2:ℝ)^q →
      ∀ (m : ℕ) (P : HKOT23.PureTomography (Nat.clog 2 n) m),
        let b := Nat.clog 2 n
        let τ := ε^2/1152
        m ≤ K →
        P.HasSelectionSemantics →
        (m : ℝ) ≤ C*(2:ℝ)^b/τ →
        (P.seedBits : ℝ) ≤ C*(2:ℝ)^b/τ*(b+1)^k*(1+Real.log (1/τ)) →
        (∀ r j, ((P.basisCircuit r j).size : ℝ) ≤ C*(b+1)^k*(1+Real.log (1/τ))) →
        (P.selection.size : ℝ)+(P.seedBits : ℝ) ≤ C*(m:ℝ)*(b+1)^k*(1+Real.log (1/τ)) →
        (P.post.size : ℝ) ≤ C*((2:ℝ)^b/τ)^k →
        (P.width : ℝ)+(P.fractionalBits : ℝ) ≤ C*(1+Real.log ((2:ℝ)^b/τ))^k →
        (∀ u : EuclideanSpace ℂ (Qubits b), ‖u‖=1 → 11/12 ≤ P.success u τ) →
        ∃ (e : ℕ) (cq : OracleCircuit gates12 (fun _ : Fin 1 => n * q + 1) (K * s + e))
          (a : ℕ) (ι : Fin n ↪ Qubits b)
          (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Qubits b))
          (place : Fin (width n q a) ↪ Fin (K*s+e))
          (pp₀ : Circuit gatesRev (K*s+e)),
          Uncontrolled cq ∧ ForwardOnly cq ∧ cq.queryCount 0 ≤ 3 ∧
          (cq.gateCount : ℝ) ≤ C' * (n / ε ^ 2) * (1 + Real.log (1 / ε)) * Real.log n ^ K' ∧
          (pp₀.size : ℝ) + ((128*(n+a+34)^4+1)*3+3+19*(a+2)*n : ℕ) ≤ C' * (n / ε) ^ K' ∧
            ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 →
            ∀ U : Matrix (Qubits (n * q + 1)) (Qubits (n * q + 1)) ℂ, IsQEX (q := q) w U →
              ‖u w‖ = 1 ∧ (∀ i, u w (ι i) = (w i : ℂ)) ∧ 11/12 ≤ P.success (u w) (ε^2/1152) ∧
              (pp₀.unitary * cq.unitary (fun _ => U)) ∈ Matrix.unitaryGroup (Qubits (K*s+e)) ℂ ∧
              let T := Qubits P.seedBits × (Fin m → Qubits b) × Qubits (P.seedBits+m*b+P.workspace)
              let p : T → ℝ := fun t =>
                (Fintype.card (Qubits P.seedBits) : ℝ)⁻¹ *
                (∏ j, Complex.normSq (((P.basisCircuit t.1 j).unitary *ᵥ (u w).ofLp) (t.2.1 j))) *
                Complex.normSq (P.post.unitary t.2.2 (P.input t.1 t.2.1))
              ∃ (x : T → Fin n → Qubits (a+1))
                (label : ({l : Fin (K*s+e) // l ∉ Set.range place} → Bool) → T)
                (amp : ({l : Fin (K*s+e) // l ∉ Set.range place} → Bool) → ℂ),
                (∀ t, estimateVector P.fractionalBits (x t) =
                  let r := (WithLp.toLp 2 fun i : Fin n => readFp (P.realWires (ι i)) P.fractionalBits t.2.2 :
                    EuclideanSpace ℝ (Fin n))
                  let im := (WithLp.toLp 2 fun i : Fin n => readFp (P.imagWires (ι i)) P.fractionalBits t.2.2 :
                    EuclideanSpace ℝ (Fin n))
                  if ‖im‖ ≤ ‖r‖ then r else im) ∧
                (∀ t, (∑ g : {l : Fin (K*s+e) // l ∉ Set.range place} → Bool,
                    if label g = t then Complex.normSq (amp g) else 0) = p t) ∧
                ∀ (eqv : Qubits (K*s+e) ≃
                      (({l : Fin (K*s+e) // l ∉ Set.range place} → Bool) × Qubits (width n q a))),
                  (∀ z, (eqv z).2 = z ∘ place) →
                  (∀ z i, (eqv z).1 i = z i.1) →
                  let V := pp₀.unitary * cq.unitary (fun _ => U)
                  let ψ : EuclideanSpace ℂ (Qubits (K*s+e)) :=
                    WithLp.toLp 2 fun z =>
                      if ∀ j : Fin e, z (Fin.natAdd (K*s) j) = false then
                        ∏ k : Fin K, dirAmp s w (splitReg K s (fun i => z (i.castAdd e)) k)
                      else 0
                  ∀ g i, act V ψ (eqv.symm (g,i)) =
                    if ((split n q a) i).1 = estimateBits (x (label g)) then
                      amp g * section5_three_qex_state (q:=q) w (((split n q a) i).2)
                    else 0 := by sorry
