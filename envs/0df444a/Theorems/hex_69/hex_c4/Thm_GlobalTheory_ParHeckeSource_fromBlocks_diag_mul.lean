-- Prove2me | Theorems.hex_69.hex_c4.Thm_GlobalTheory_ParHeckeSource_fromBlocks_diag_mul
-- name    : GlobalTheory.ParHeckeSource.fromBlocks_diag_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:52:18.187374+00:00
-- url     : https://prove2.me/theorems/69c452cb-0eb0-587a-ab32-6ce0405bafa0
-- title:
--   Par Hecke Source: from Blocks diag mul
-- statement:
--   The Par Hecke Source construction uses the from Blocks diag mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LowerDiagonalBlockAsGLMemIntegralGeneralLinear.lean#L84-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LowerDiagonalBlockAsGLMemIntegralGeneralLinear.lean#L84-L88

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_f1.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricDatumEigenvectorTwoBlockParahoric
import Definitions.hex_c5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerDiagonalBlockAsGLMemIntegralGeneralLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
noncomputable section
open GlobalTheory GlobalTheory.ParHeckeSource
variable {k : Type} [Field k] [ValuativeRel k]
variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]

theorem GlobalTheory.ParHeckeSource.fromBlocks_diag_mul {D' c d : Type} [Fintype c] [Fintype d] (S : Matrix D' D k) (W : Matrix (A ⊕ D) (c ⊕ d) k) :
    fromBlocks (1 : Matrix A A k) 0 0 S * W =
      fromBlocks W.toBlocks₁₁ W.toBlocks₁₂ (S * W.toBlocks₂₁) (S * W.toBlocks₂₂) := by sorry
