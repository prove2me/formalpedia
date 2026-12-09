-- Prove2me | Theorems.hex_ba.hex_64.Thm_QuantumLTF_Membership_Supplement_active_direction_amplitude_factor
-- name    : QuantumLTF.Membership.Supplement.active_direction_amplitude_factor
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T11:31:16.685288+00:00
-- url     : https://prove2.me/theorems/ba64a5d9-ec4a-5388-b756-d10746da73e6
-- title:
--   Exact tensor amplitude and normalization for active and unused direction copies
-- statement:
--   The clean high bits contribute zero away from the zero string. The active low bits give the padded direction vector, and the unused copies have total squared amplitude one.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_83.hex_19.Def_QuantumLTF_Membership_Supplement_dirTensorPow
import Theorems.hex_8e.hex_26.Thm_QuantumLTF_Membership_Supplement_dirAmp_clean_high_bits
import Theorems.hex_fa.hex_8d.Thm_QuantumLTF_Membership_Supplement_dirTensorPow_marginal_first
open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement

open Classical in
theorem QuantumLTF.Membership.Supplement.active_direction_amplitude_factor {n : ℕ} (a b m k : ℕ) (hn : n ≤ 2^b)
    (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖ = 1) :
    let u : EuclideanSpace ℂ (Qubits b) := WithLp.toLp 2 (dirAmp b w)
    let inactive (z : Fin k → Qubits (a+b)) := ∏ j, dirAmp (a+b) w (z j)
    ‖u‖ = 1 ∧ (∑ z, Complex.normSq (inactive z)) = 1 ∧
    ∀ (high : Fin m → Qubits a) (low : Fin m → Qubits b) (z : Fin k → Qubits (a+b)),
      (∏ j, dirAmp (a+b) w (Fin.append (fun j : Fin m => Fin.append (high j) (low j)) z j)) =
        if ∀ j, high j = (fun _ => false) then (∏ j, u (low j))*inactive z else 0 := by sorry
