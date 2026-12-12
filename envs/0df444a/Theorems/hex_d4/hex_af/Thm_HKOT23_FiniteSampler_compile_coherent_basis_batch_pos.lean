-- Prove2me | Theorems.hex_d4.hex_af.Thm_HKOT23_FiniteSampler_compile_coherent_basis_batch_pos
-- name    : HKOT23.FiniteSampler.compile_coherent_basis_batch_pos
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T16:48:48.976675+00:00
-- url     : https://prove2.me/theorems/d4af8f94-7ece-50ad-9640-0e5cd7f99e96
-- title:
--   Coherent circuit for adjoint local walks on nonempty registers
-- statement:
--   Compile every adjoint word and coherently select it from the per-copy seed. The circuit retains all seed bits, restores clean ancillas, and meets the stated size bound.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_e4.hex_b8.Def_HKOT23Verified_HKOT23HaarReference
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
import Mathlib
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Matrix ContinuousLinearMap InnerProductSpace MeasureTheory HKOT23
open scoped Matrix.Norms.L2Operator ENNReal

open Classical in
theorem HKOT23.FiniteSampler.compile_coherent_basis_batch_pos :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (b m L h₀ : ℕ), 1 ≤ b → ∀
      (g : Qubits h₀ → Matrix.unitaryGroup (Qubits b) ℂ),
      (∀ w, ∃ (q : ℕ) (e : Fin q ↪ Fin b) (A : Matrix.unitaryGroup (Qubits q) ℂ),
        q ≤ 2 ∧ (g w).val = embedOp A.val e ∧
          ∀ i j, ∃ re im : Fin 11, A.val i j = ((re.val:ℂ)-5+((im.val:ℂ)-5)*Complex.I)/5) →
      ∃ (P : PureTomography b m)
        (seed : Qubits P.seedBits ≃ (Fin m → Qubits (L*h₀)))
        (loc : Fin m → Fin L → Fin h₀ ↪ Fin P.seedBits),
        P.HasSelectionSemantics ∧
        P.seedBits = m*L*h₀ ∧
        (∀ r j, ((P.basisCircuit r j).size : ℝ) ≤ K*(L:ℝ)) ∧
        (P.selection.size : ℝ)+(P.seedBits : ℝ) ≤
          K*(m:ℝ)*(L:ℝ)*(2:ℝ)^h₀*(h₀+1:ℝ) ∧
        (∀ r j t i, seed r j (finProdFinEquiv (t,i)) = r (loc j t i)) ∧
        ∀ r j, (P.basisCircuit r j).unitary =
          ((List.ofFn (fun t : Fin L => (g (r ∘ loc j t)).val)).reverse.prod)ᴴ := by sorry
