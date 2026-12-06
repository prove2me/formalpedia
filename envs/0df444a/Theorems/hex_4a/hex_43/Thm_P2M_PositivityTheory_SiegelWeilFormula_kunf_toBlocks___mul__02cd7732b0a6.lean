-- Prove2me | Theorems.hex_4a.hex_43.Thm_P2M_PositivityTheory_SiegelWeilFormula_kunf_toBlocks___mul__02cd7732b0a6
-- name    : P2M_PositivityTheory_SiegelWeilFormula_kunf_toBlocks___mul__02cd7732b0a6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T21:14:55.955504+00:00
-- url     : https://prove2.me/theorems/4a438886-3692-5d3d-b70b-bc66e780def9
-- title:
--   P2 M Positivity Theory Siegel Weil Formula kunf to Blocks   mul  02cd7732b0a6: P2 M Positivity Theory Siegel Weil Formula kunf to Blocks   mul  02cd7732b0a6
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula kunf to Blocks   mul  02cd7732b0a6 construction uses the P2 M Positivity Theory Siegel Weil Formula kunf to Blocks   mul  02cd7732b0a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/UnfoldingCompactness/MemStabiliserIffFrameLowerBlock.lean#L154-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/UnfoldingCompactness/MemStabiliserIffFrameLowerBlock.lean#L154-L157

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

theorem P2M_PositivityTheory_SiegelWeilFormula_kunf_toBlocks___mul__02cd7732b0a6 {R : Type} [CommRing R] (X Z : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    (X * Z).toBlocks₂₁ = X.toBlocks₂₁ * Z.toBlocks₁₁ + X.toBlocks₂₂ * Z.toBlocks₂₁ := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«kunf».«toBlocks₂₁_mul'» := P2M_PositivityTheory_SiegelWeilFormula_kunf_toBlocks___mul__02cd7732b0a6
