-- Prove2me | Theorems.hex_77.hex_b7.Thm_BN_isCompletelyPositive_M_of_tied_minimizers
-- name    : BN.isCompletelyPositive_M_of_tied_minimizers
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:56:33.137124+00:00
-- url     : https://prove2.me/theorems/77b74b3e-e28f-552d-8129-a4a63c0faef9
-- title:
--   BN: is Completely Positive M of tied minimizers
-- statement:
--   **HP05.** Open half-plane with a tied supporting ray: perturb into the
--   open cone so the contact is unique, apply HP04, and pass to the limit.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L1076-L1165
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L1076-L1165

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 400000

theorem BN.isCompletelyPositive_M_of_tied_minimizers (z : n → Fin 2 → ℝ)
    (hnz : ∀ i, z i ≠ 0)
    (hopen : ∃ w : Fin 2 → ℝ, w ≠ 0 ∧ ∀ i, 0 < w ⬝ᵥ z i)
    (hneg : ∃ i j, z i ⬝ᵥ z j < 0) (i0 : n)
    (hside : ∀ i, 0 ≤ det2 (normalize (z i0)) (z i))
    (_htied : ¬ ∀ i, det2 (normalize (z i0)) (z i) = 0 → i = i0) :
    IsCompletelyPositive (M (gram z)) := by sorry
