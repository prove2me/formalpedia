-- Prove2me | Theorems.hex_ab.hex_4b.Thm_GlobalTheory_ParHeckeSource_lowerDiagonalBlockAsGL_val_eq_toBlocks_two_two
-- name    : GlobalTheory.ParHeckeSource.lowerDiagonalBlockAsGL_val_eq_toBlocks_two_two
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:52:10.410453+00:00
-- url     : https://prove2.me/theorems/ab4b9f17-6d5e-5d11-89c6-1715abf9130b
-- title:
--   Par Hecke Source: lower Diagonal Block As GL val eq to Blocks two two
-- statement:
--   The Par Hecke Source construction uses the lower Diagonal Block As GL val eq to Blocks two two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LowerDiagonalBlockAsGLMemIntegralGeneralLinear.lean#L218-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LowerDiagonalBlockAsGLMemIntegralGeneralLinear.lean#L218-L223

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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]

theorem GlobalTheory.ParHeckeSource.lowerDiagonalBlockAsGL_val_eq_toBlocks_two_two {j : GL (A ⊕ D) k} (hj : j ∈ parahoric k A D) : (lowerDiagonalBlockAsGL j).val = j.val.toBlocks₂₂ := by sorry
