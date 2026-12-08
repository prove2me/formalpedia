-- Prove2me | Theorems.hex_c2.hex_9f.Thm_GlobalTheory_FlagFibre_lowPos_bijective
-- name    : GlobalTheory.FlagFibre.lowPos_bijective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T02:18:02.876724+00:00
-- url     : https://prove2.me/theorems/c29fa020-4448-5fdd-9b42-51a4c7b5b126
-- title:
--   Flag Fibre: low Pos bijective
-- statement:
--   The Flag Fibre construction uses the low Pos bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MeasurePreservingGlueLowerUnitriangularBlocks.lean#L23-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MeasurePreservingGlueLowerUnitriangularBlocks.lean#L23-L35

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

theorem GlobalTheory.FlagFibre.lowPos_bijective {e : Fin r ≃ Fin p ⊕ Fin q} (he : IsBlockSL2Embedding e) : Function.Bijective (lowPos he) := by sorry
