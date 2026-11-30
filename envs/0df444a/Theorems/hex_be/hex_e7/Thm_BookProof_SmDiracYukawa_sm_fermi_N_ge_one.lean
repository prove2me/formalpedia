-- Prove2me | Theorems.hex_be.hex_e7.Thm_BookProof_SmDiracYukawa_sm_fermi_N_ge_one
-- name    : BookProof.SmDiracYukawa.sm_fermi_N_ge_one
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T17:47:47.464871+00:00
-- url     : https://prove2.me/theorems/bee7f65a-79e5-4ae3-8590-213fb2f0dfa0
-- title:
--   `BookProof.SmDiracYukawa.sm_fermi_N_ge_one` (hom : ∀ i, 0 ≤ om i) (hc0 : 1 ≤ c0) (x : fullDom n) : ‖(x : FermiFock n)‖ ^ 2 ≤ quadForm (onFull (smFermiN om c0)) x
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmDiracYukawa`.
--
--   `BookProof.SmDiracYukawa.sm_fermi_N_ge_one` (hom : ∀ i, 0 ≤ om i) (hc0 : 1 ≤ c0) (x : fullDom n) : ‖(x : FermiFock n)‖ ^ 2 ≤ quadForm (onFull (smFermiN om c0)) x
--
--   Formalization note: Lean 4 identifier `BookProof.SmDiracYukawa.sm_fermi_N_ge_one`.

-- Generated from ChapterSmDiracYukawa.lean — theorem BookProof.SmDiracYukawa.sm_fermi_N_ge_one
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Mathlib
import Definitions.hex_4b.hex_28.Def_ChapterSmDiracYukawa
import Definitions.hex_e3.hex_c8.Def_ChapterAbelianDiagonalCountable
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_2e.hex_c5.Def_ChapterSmCarAlgebra
open BookProof.ChapterAbelianDiagonalCountable
open BookProof.SmCar
open BookProof.SmDiracYukawa



open Finset Matrix
open BookProof.SmCar BookProof.FarisLavine

variable {n : ℕ}

noncomputable section

variable {hD M : Matrix (Fin n) (Fin n) ℂ} {z : ℂ} {om : Fin n → ℝ} {c0 : ℝ}

theorem BookProof.SmDiracYukawa.sm_fermi_N_ge_one (hom : ∀ i, 0 ≤ om i) (hc0 : 1 ≤ c0) (x : fullDom n) :
    ‖(x : FermiFock n)‖ ^ 2 ≤ quadForm (onFull (smFermiN om c0)) x := by sorry
