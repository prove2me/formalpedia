-- Prove2me | Theorems.hex_a6.hex_c5.Thm_PositivityTheory_SiegelWeilFormula_kunf_conj_blocks
-- name    : PositivityTheory.SiegelWeilFormula.kunf.conj_blocks
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T21:15:20.080998+00:00
-- url     : https://prove2.me/theorems/a6c50d3a-b750-5715-9bbd-3714bd5e18f6
-- title:
--   kunf: conj blocks
-- statement:
--   The kunf construction uses the conj blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/UnfoldingCompactness/MemStabiliserIffFrameLowerBlock.lean#L159-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/UnfoldingCompactness/MemStabiliserIffFrameLowerBlock.lean#L159-L162

import Definitions.hex_72.hex_6d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_MatrixOfUnipotentFrame
import Definitions.hex_54.hex_de.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_CellsSub
import Definitions.hex_08.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_MemStabiliserIffFrameLowerBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.kunf
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {Y : Spc F E n} {b : GL (Fin n ⊕ Fin n) E} {nb : nA σ Y b → G2 σ Y}

theorem PositivityTheory.SiegelWeilFormula.kunf.conj_blocks {R : Type} [CommRing R] (a bb c d a' b' c' d' β : Matrix (Fin n) (Fin n) R) :
    Matrix.fromBlocks a bb c d * Matrix.fromBlocks 0 β 0 0 * Matrix.fromBlocks a' b' c' d' =
      Matrix.fromBlocks (a * β * c') (a * β * d') (c * β * c') (c * β * d') := by sorry
