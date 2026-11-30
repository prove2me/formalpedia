-- Prove2me | Theorems.hex_59.hex_d5.Thm_BookProof_SmDiracYukawa_sm_fermi_N_nonneg
-- name    : BookProof.SmDiracYukawa.sm_fermi_N_nonneg
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T13:53:01.92879+00:00
-- url     : https://prove2.me/theorems/59d51c55-9591-467d-b257-22974e4f1a84
-- title:
--   `BookProof.SmDiracYukawa.sm_fermi_N_nonneg` (hom : ∀ i, 0 ≤ om i) (hc0 : 1 ≤ c0) (x : fullDom n) : 0 ≤ quadForm (onFull (smFermiN om c0)) x
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmDiracYukawa`.
--
--   `BookProof.SmDiracYukawa.sm_fermi_N_nonneg` (hom : ∀ i, 0 ≤ om i) (hc0 : 1 ≤ c0) (x : fullDom n) : 0 ≤ quadForm (onFull (smFermiN om c0)) x
--
--   Formalization note: Lean 4 identifier `BookProof.SmDiracYukawa.sm_fermi_N_nonneg`.

-- Generated from ChapterSmDiracYukawa.lean — theorem BookProof.SmDiracYukawa.sm_fermi_N_nonneg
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

theorem BookProof.SmDiracYukawa.sm_fermi_N_nonneg (hom : ∀ i, 0 ≤ om i) (hc0 : 1 ≤ c0) (x : fullDom n) :
    0 ≤ quadForm (onFull (smFermiN om c0)) x := by sorry
