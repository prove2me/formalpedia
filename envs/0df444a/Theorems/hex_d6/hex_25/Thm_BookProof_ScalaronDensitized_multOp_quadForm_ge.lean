-- Prove2me | Theorems.hex_d6.hex_25.Thm_BookProof_ScalaronDensitized_multOp_quadForm_ge
-- name    : BookProof.ScalaronDensitized.multOp_quadForm_ge
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T11:21:53.051167+00:00
-- url     : https://prove2.me/theorems/d625fbdf-1c72-4793-90c0-2840b841aa27
-- title:
--   `BookProof.ScalaronDensitized.multOp_quadForm_ge` (mu : Measure X) {g : X → ℝ} (hg : Measurable g) {c : ℝ} (hc : ∀ a, -c ≤ g a) (f : boundedEnergyCore mu g) : -c * ‖(f : Lp ℂ 2 mu)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterScalaronDensitizedTransfer`.
--
--   `BookProof.ScalaronDensitized.multOp_quadForm_ge` (mu : Measure X) {g : X → ℝ} (hg : Measurable g) {c : ℝ} (hc : ∀ a, -c ≤ g a) (f : boundedEnergyCore mu g) : -c * ‖(f : Lp ℂ 2 mu)‖ ^ 2 ≤ quadForm ((boundedEnergyCore mu g).subtype.comp (multOp mu hg)) f
--
--   Formalization note: Lean 4 identifier `BookProof.ScalaronDensitized.multOp_quadForm_ge`.

-- Generated from ChapterScalaronDensitizedTransfer.lean — theorem BookProof.ScalaronDensitized.multOp_quadForm_ge
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_de.hex_41.Def_ChapterQuantumGravityDensitized
import Definitions.hex_75.hex_7a.Def_ChapterQuantumGravityHalfDensity
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Mathlib
import Definitions.hex_7a.hex_00.Def_ChapterScalaronDensitizedTransfer
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_8c.hex_4d.Def_ChapterLinftyMultiplication
import Definitions.hex_89.hex_2a.Def_ChapterNavierStokesFockContinuum
open BookProof.ChapterLinftyMultiplication
open BookProof.NavierStokesFlow.FockContinuum
open BookProof.ScalaronDensitized



open MeasureTheory Set Filter Topology
open BookProof.Starobinsky BookProof.QuantumGravityDensitized
open BookProof.QuantumGravityHalfDensity
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.FockContinuum
open BookProof.FarisLavine BookProof.StoneBridge
open BookProof.ChapterStoneResolvent BookProof.EsaClosure

noncomputable section

variable (M alpha : ℝ)
variable {X : Type*} [MeasurableSpace X]

theorem BookProof.ScalaronDensitized.multOp_quadForm_ge (mu : Measure X) {g : X → ℝ} (hg : Measurable g) {c : ℝ}
    (hc : ∀ a, -c ≤ g a) (f : boundedEnergyCore mu g) :
    -c * ‖(f : Lp ℂ 2 mu)‖ ^ 2
      ≤ quadForm ((boundedEnergyCore mu g).subtype.comp (multOp mu hg)) f := by sorry
