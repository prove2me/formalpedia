-- Prove2me | Theorems.hex_b5.hex_05.Thm_HKOT23_success_requires_positive_output_width
-- name    : HKOT23.success_requires_positive_output_width
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-08T19:09:33.490476+00:00
-- url     : https://prove2.me/theorems/b5051266-a632-51d5-94f8-80009f0e98db
-- title:
--   Successful tomography requires positive output width
-- statement:
--   On at least one qubit, suppose a finite pure-state tomography circuit achieves strictly positive success probability for every unit vector at infidelity tolerance strictly below one. Then the component output word width is positive.
-- source:
--   Physical circuit auxiliary for Krivcenko, Nguyen and de Wolf, https://arxiv.org/html/2609.40331v3, Theorems 5.6 and 5.8

import Mathlib
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Membership HKOT23 InnerProductSpace

theorem HKOT23.success_requires_positive_output_width {b m : ℕ} (hb : 1 ≤ b) (P : PureTomography b m)
    (τ : ℝ) (hτ : τ < 1)
    (hP : ∀ u : EuclideanSpace ℂ (Qubits b), ‖u‖=1 → 0 < P.success u τ) :
    0 < P.width := by sorry
