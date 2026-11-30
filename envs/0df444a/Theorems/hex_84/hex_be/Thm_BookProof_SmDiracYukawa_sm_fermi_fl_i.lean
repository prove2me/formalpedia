-- Prove2me | Theorems.hex_84.hex_be.Thm_BookProof_SmDiracYukawa_sm_fermi_fl_i
-- name    : BookProof.SmDiracYukawa.sm_fermi_fl_i
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T17:48:18.342198+00:00
-- url     : https://prove2.me/theorems/84bea345-2401-4168-91ad-1ae06bac24d2
-- title:
--   `BookProof.SmDiracYukawa.sm_fermi_fl_i` (hom : ∀ i, 0 ≤ om i) (hc0 : 1 ≤ c0) (x : fullDom n) : |quadForm (onFull (smFermiHam hD M z)) x| ≤ smFermiBound hD M z * quadForm (onFull (s
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmDiracYukawa`.
--
--   `BookProof.SmDiracYukawa.sm_fermi_fl_i` (hom : ∀ i, 0 ≤ om i) (hc0 : 1 ≤ c0) (x : fullDom n) : |quadForm (onFull (smFermiHam hD M z)) x| ≤ smFermiBound hD M z * quadForm (onFull (smFermiN om c0)) x
--
--   Formalization note: Lean 4 identifier `BookProof.SmDiracYukawa.sm_fermi_fl_i`.

-- Generated from ChapterSmDiracYukawa.lean — theorem BookProof.SmDiracYukawa.sm_fermi_fl_i
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Mathlib
import Definitions.hex_4b.hex_28.Def_ChapterSmDiracYukawa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_2e.hex_c5.Def_ChapterSmCarAlgebra
open BookProof.SmCar
open BookProof.SmDiracYukawa



open Finset Matrix
open BookProof.SmCar BookProof.FarisLavine

variable {n : ℕ}

noncomputable section

variable {hD M : Matrix (Fin n) (Fin n) ℂ} {z : ℂ} {om : Fin n → ℝ} {c0 : ℝ}

theorem BookProof.SmDiracYukawa.sm_fermi_fl_i (hom : ∀ i, 0 ≤ om i) (hc0 : 1 ≤ c0) (x : fullDom n) :
    |quadForm (onFull (smFermiHam hD M z)) x|
      ≤ smFermiBound hD M z * quadForm (onFull (smFermiN om c0)) x := by sorry
