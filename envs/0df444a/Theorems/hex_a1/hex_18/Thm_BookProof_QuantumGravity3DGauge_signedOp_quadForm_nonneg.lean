-- Prove2me | Theorems.hex_a1.hex_18.Thm_BookProof_QuantumGravity3DGauge_signedOp_quadForm_nonneg
-- name    : BookProof.QuantumGravity3DGauge.signedOp_quadForm_nonneg
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T04:59:35.481748+00:00
-- url     : https://prove2.me/theorems/a1186eb6-8721-475d-8ae3-454be4edcc47
-- title:
--   The Lean 4 theorem `signedOp_quadForm_nonneg` in the `ChapterQuantumGravity3DGauge` chapter of the timepiece formalization
-- statement:
--   Formal statement of `BookProof.QuantumGravity3DGauge.signedOp_quadForm_nonneg` from the timepiece Lean 4 formalization.
-- source:
--   https://github.com/leonardopedro/timepiece

-- Generated from ChapterQuantumGravity3DGauge.lean — theorem BookProof.QuantumGravity3DGauge.signedOp_quadForm_nonneg
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Definitions.hex_de.hex_41.Def_ChapterQuantumGravityDensitized
import Mathlib
import Definitions.hex_58.hex_53.Def_ChapterQuantumGravity3DGauge
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
open BookProof.QuantumGravity3DGauge



open MeasureTheory Complex MvPolynomial Filter Topology
open BookProof.HermiteProductCore BookProof.YangMillsHermite BookProof.YangMillsFriedrichs
open BookProof.FarisLavine BookProof.FriedrichsExtension BookProof.HermiteGalerkin
open BookProof.HashimotoShiftInvert BookProof.QuantumGravityDensitized

noncomputable section

variable {d : ℕ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {D : Submodule ℂ F}

theorem BookProof.QuantumGravity3DGauge.signedOp_quadForm_nonneg {n m : ℕ} {kappa : Fin n → ℝ} {pi : Fin n → D →ₗ[ℂ] D}
    {Bf : Fin m → D →ₗ[ℂ] D} (hk : ∀ i, 0 ≤ kappa i)
    (hpi : ∀ i, SymmetricOn D (D.subtype.comp (pi i)))
    (hB : ∀ a, SymmetricOn D (D.subtype.comp (Bf a))) (x : D) :
    0 ≤ quadForm (signedOp kappa pi Bf) x := by sorry
