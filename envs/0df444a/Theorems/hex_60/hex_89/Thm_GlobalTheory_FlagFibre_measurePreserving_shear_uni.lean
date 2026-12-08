-- Prove2me | Theorems.hex_60.hex_89.Thm_GlobalTheory_FlagFibre_measurePreserving_shear_uni
-- name    : GlobalTheory.FlagFibre.measurePreserving_shear_uni
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T02:18:41.820779+00:00
-- url     : https://prove2.me/theorems/60891f64-4571-54a2-a9ad-e51814138e58
-- title:
--   Flag Fibre: measure Preserving shear uni
-- statement:
--   The Flag Fibre construction uses the measure Preserving shear uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MeasurePreservingGlueLowerUnitriangularBlocks.lean#L48-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MeasurePreservingGlueLowerUnitriangularBlocks.lean#L48-L58

import Mathlib
import Definitions.hex_c4.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBlockOrderedSumEquivTrueIndex
import Definitions.hex_ab.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VecOfMulToMatMul
import Definitions.hex_df.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurePreservingGlueLowerUnitriangularBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField MeasureTheory Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.HodgeDomain GlobalTheory.TrueCx GlobalTheory.FlagFibre
open scoped ComplexOrder ENNReal
open GlobalTheory GlobalTheory.FlagFibre
variable {r p q : ℕ}

theorem GlobalTheory.FlagFibre.measurePreserving_shear_uni :
    MeasurePreserving (fun w : (Fin p × Fin q → ℂ) × (Low q → ℂ) × (Low p → ℂ) =>
      (vecOf (toMat w.1 * uni w.2.1), w.2)) volume volume := by sorry
