-- Prove2me | Theorems.hex_4b.hex_26.Thm_GlobalTheory_ParHeckeSource_mul_fromBlocks_diag
-- name    : GlobalTheory.ParHeckeSource.mul_fromBlocks_diag
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:52:10.612738+00:00
-- url     : https://prove2.me/theorems/4b26890d-3d10-5208-8ac9-38b1cc52119d
-- title:
--   Par Hecke Source: mul from Blocks diag
-- statement:
--   The Par Hecke Source construction uses the mul from Blocks diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LowerDiagonalBlockAsGLMemIntegralGeneralLinear.lean#L90-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LowerDiagonalBlockAsGLMemIntegralGeneralLinear.lean#L90-L94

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

theorem GlobalTheory.ParHeckeSource.mul_fromBlocks_diag {r s : Type} [Fintype r] [Fintype s] (W : Matrix (r ⊕ s) (A ⊕ D) k) (T : Matrix D D k) :
    W * fromBlocks (1 : Matrix A A k) 0 0 T =
      fromBlocks W.toBlocks₁₁ (W.toBlocks₁₂ * T) W.toBlocks₂₁ (W.toBlocks₂₂ * T) := by sorry
