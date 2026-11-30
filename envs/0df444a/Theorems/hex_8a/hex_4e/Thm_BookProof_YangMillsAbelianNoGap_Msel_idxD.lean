-- Prove2me | Theorems.hex_8a.hex_4e.Thm_BookProof_YangMillsAbelianNoGap_Msel_idxD
-- name    : BookProof.YangMillsAbelianNoGap.Msel_idxD
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T18:37:13.922599+00:00
-- url     : https://prove2.me/theorems/8a4ed61f-e360-4485-af0f-a61ca0775073
-- title:
--   `BookProof.YangMillsAbelianNoGap.Msel_idxD` (M₁ M₂ : ℕ) (j k : Fin 3) (a : Fin 8) : Msel M₁ M₂ (idxD j k a) = M₂
-- statement:
--   Prove the following Lean 4 theorem from `ChapterYangMillsAbelianNoGap`.
--
--   `BookProof.YangMillsAbelianNoGap.Msel_idxD` (M₁ M₂ : ℕ) (j k : Fin 3) (a : Fin 8) : Msel M₁ M₂ (idxD j k a) = M₂
--
--   Formalization note: Lean 4 identifier `BookProof.YangMillsAbelianNoGap.Msel_idxD`.

-- Generated from ChapterYangMillsAbelianNoGap.lean — theorem BookProof.YangMillsAbelianNoGap.Msel_idxD
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_b7.hex_ab.Def_ChapterGaussCoordCombo
import Definitions.hex_08.hex_84.Def_ChapterSqueezedGaussStates
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Mathlib
import Definitions.hex_b5.hex_02.Def_ChapterYangMillsAbelianNoGap
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
open BookProof.YangMillsHermite
open BookProof.YangMillsAbelianNoGap



open MvPolynomial MeasureTheory
open BookProof.HermiteProductCore BookProof.GaussCoordCombo BookProof.SqueezedGaussStates
open BookProof.YangMillsHermite BookProof.FarisLavine BookProof.HermiteGalerkin

noncomputable section

variable {d : ℕ}

variable (vf : Fin d → ℝ) (Mf : Fin d → ℕ)

theorem BookProof.YangMillsAbelianNoGap.Msel_idxD (M₁ M₂ : ℕ) (j k : Fin 3) (a : Fin 8) : Msel M₁ M₂ (idxD j k a) = M₂ := by sorry
