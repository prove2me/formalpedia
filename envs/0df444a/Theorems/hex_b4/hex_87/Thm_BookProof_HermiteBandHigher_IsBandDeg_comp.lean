-- Prove2me | Theorems.hex_b4.hex_87.Thm_BookProof_HermiteBandHigher_IsBandDeg_comp
-- name    : BookProof.HermiteBandHigher.IsBandDeg.comp
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T12:03:37.208189+00:00
-- url     : https://prove2.me/theorems/b487ef39-ab4c-41ec-9356-936454f78f98
-- title:
--   `BookProof.HermiteBandHigher.IsBandDeg.comp` {m₁ m₂ : ℕ} {T U : MvPolynomial (Fin d) ℂ →ₗ[ℂ] MvPolynomial (Fin d) ℂ} (hU : IsBandDeg m₂ U) (hT : IsBandDeg m₁ T) : IsBandDeg...
-- statement:
--   Prove the following Lean 4 theorem from `ChapterHermiteBandCalculusHigher`.
--
--   `BookProof.HermiteBandHigher.IsBandDeg.comp` {m₁ m₂ : ℕ} {T U : MvPolynomial (Fin d) ℂ →ₗ[ℂ] MvPolynomial (Fin d) ℂ} (hU : IsBandDeg m₂ U) (hT : IsBandDeg m₁ T) : IsBandDeg (m₁ + m₂) (U ∘ₗ T)
--
--   Formalization note: Lean 4 identifier `BookProof.HermiteBandHigher.IsBandDeg.comp`.

-- Generated from ChapterHermiteBandCalculusHigher.lean — theorem BookProof.HermiteBandHigher.IsBandDeg.comp
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_bf.hex_6c.Def_ChapterHermiteBandCalculus
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Mathlib
import Definitions.hex_20.hex_70.Def_ChapterHermiteBandCalculusHigher
open BookProof.HermiteBandHigher



noncomputable section

open MvPolynomial BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.HermiteBand BookProof.YangMillsHermite
open BookProof.NavierStokesFlow.DifferentialL2

variable {d : ℕ}

theorem BookProof.HermiteBandHigher.IsBandDeg.comp {m₁ m₂ : ℕ} {T U : MvPolynomial (Fin d) ℂ →ₗ[ℂ] MvPolynomial (Fin d) ℂ}
    (hU : IsBandDeg m₂ U) (hT : IsBandDeg m₁ T) : IsBandDeg (m₁ + m₂) (U ∘ₗ T) := by sorry
