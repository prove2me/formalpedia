-- Prove2me | Theorems.hex_7c.hex_52.Thm_BookProof_QgMultiHalfDensity_qgProd_ae_inv_prime
-- name    : BookProof.QgMultiHalfDensity.qgProd_ae_inv_prime
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T00:33:47.051993+00:00
-- url     : https://prove2.me/theorems/7c526348-2aa6-4b17-86f3-7623fefac534
-- title:
--   BookProof.QgMultiHalfDensity.qgProd_ae_inv'
-- statement:
--   BookProof.QgMultiHalfDensity.qgProd_ae_inv'

-- Generated from ChapterQgMultiHalfDensity.lean — theorem BookProof.QgMultiHalfDensity.qgProd_ae_inv'
import Definitions.hex_89.hex_2a.Def_ChapterNavierStokesFockContinuum
import Mathlib
import Definitions.hex_41.hex_7b.Def_ChapterQgMultiHalfDensity
import Definitions.hex_75.hex_7a.Def_ChapterQuantumGravityHalfDensity
import Definitions.hex_7a.hex_00.Def_ChapterScalaronDensitizedTransfer
open BookProof.QuantumGravityHalfDensity
open BookProof.ScalaronDensitized
open BookProof.QgMultiHalfDensity



open MeasureTheory Set
open BookProof.NavierStokesFlow.FockContinuum
open BookProof.QuantumGravityHalfDensity

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {mu : Measure X} {nu : Measure Y} {Phi : X → Y} {Psi : Y → X}
variable {g : Y → ℝ}
variable {X : Type*} [MeasurableSpace X] (mu : Measure X)

theorem BookProof.QgMultiHalfDensity.qgProd_ae_inv_prime :
    ∀ᵐ p ∂(BookProof.ScalaronDensitized.physMeasure.prod mu),
      qgProdSquare (qgProdSqrt p) = p := by sorry
