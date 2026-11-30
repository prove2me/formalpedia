-- Prove2me | Theorems.hex_c3.hex_7e.Thm_BookProof_SmDiracYukawa_sm_fermi_fl_iii
-- name    : BookProof.SmDiracYukawa.sm_fermi_fl_iii
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T17:48:39.600927+00:00
-- url     : https://prove2.me/theorems/c37e8386-fcc1-4950-b74b-afee6c438013
-- title:
--   `BookProof.SmDiracYukawa.sm_fermi_fl_iii` (hom : ∀ i, 0 ≤ om i) (hc0 : 1 ≤ c0) (x : fullDom n) : |(inner ℂ (x : FermiFock n) (dcommOp (smFermiHam hD M z) (smFermiN om c0) (x : Ferm
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmDiracYukawa`.
--
--   `BookProof.SmDiracYukawa.sm_fermi_fl_iii` (hom : ∀ i, 0 ≤ om i) (hc0 : 1 ≤ c0) (x : fullDom n) : |(inner ℂ (x : FermiFock n) (dcommOp (smFermiHam hD M z) (smFermiN om c0) (x : FermiFock n)) : ℂ).re| ≤ (4 * smFermiBound hD M z * smFermiOm om c0 ^ 2) * ‖smFermiN om c0 (x : FermiFock n)‖ ^ 2
--
--   Formalization note: Lean 4 identifier `BookProof.SmDiracYukawa.sm_fermi_fl_iii`.

-- Generated from ChapterSmDiracYukawa.lean — theorem BookProof.SmDiracYukawa.sm_fermi_fl_iii
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Mathlib
import Definitions.hex_4b.hex_28.Def_ChapterSmDiracYukawa
import Definitions.hex_2e.hex_c5.Def_ChapterSmCarAlgebra
open BookProof.SmCar
open BookProof.SmDiracYukawa



open Finset Matrix
open BookProof.SmCar BookProof.FarisLavine

variable {n : ℕ}

noncomputable section

variable {hD M : Matrix (Fin n) (Fin n) ℂ} {z : ℂ} {om : Fin n → ℝ} {c0 : ℝ}

theorem BookProof.SmDiracYukawa.sm_fermi_fl_iii (hom : ∀ i, 0 ≤ om i) (hc0 : 1 ≤ c0) (x : fullDom n) :
    |(inner ℂ (x : FermiFock n)
        (dcommOp (smFermiHam hD M z) (smFermiN om c0) (x : FermiFock n)) : ℂ).re|
      ≤ (4 * smFermiBound hD M z * smFermiOm om c0 ^ 2)
        * ‖smFermiN om c0 (x : FermiFock n)‖ ^ 2 := by sorry
