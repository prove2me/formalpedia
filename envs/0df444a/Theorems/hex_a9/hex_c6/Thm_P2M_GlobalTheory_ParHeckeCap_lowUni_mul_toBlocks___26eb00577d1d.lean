-- Prove2me | Theorems.hex_a9.hex_c6.Thm_P2M_GlobalTheory_ParHeckeCap_lowUni_mul_toBlocks___26eb00577d1d
-- name    : P2M_GlobalTheory_ParHeckeCap_lowUni_mul_toBlocks___26eb00577d1d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:36.268627+00:00
-- url     : https://prove2.me/theorems/a9c66799-e2a2-5d49-ac42-24e2c845a86a
-- title:
--   P2 M Global Theory Par Hecke Cap low Uni mul to Blocks   26eb00577d1d: P2 M Global Theory Par Hecke Cap low Uni mul to Blocks   26eb00577d1d
-- statement:
--   The P2 M Global Theory Par Hecke Cap low Uni mul to Blocks   26eb00577d1d construction uses the P2 M Global Theory Par Hecke Cap low Uni mul to Blocks   26eb00577d1d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ParahoricDoubleCosetValuation.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ParahoricDoubleCosetValuation.lean#L34-L38

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_4d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValTwoBlockParahoricInfTorusConjBlockwise
import Definitions.hex_5f.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricDoubleCosetValuation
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
open GlobalTheory GlobalTheory.ParHeckeCap

theorem P2M_GlobalTheory_ParHeckeCap_lowUni_mul_toBlocks___26eb00577d1d {k : Type} [Field k] {A D : Type} [Fintype A] [DecidableEq A] [Fintype D]
    [DecidableEq D] (X : Matrix D A k) (M : Matrix (A ⊕ D) (A ⊕ D) k) :
    (fromBlocks 1 0 X 1 * M).toBlocks₂₁ = X * M.toBlocks₁₁ + M.toBlocks₂₁ := by sorry

alias «GlobalTheory».«ParHeckeCap».«lowUni_mul_toBlocks₂₁» := P2M_GlobalTheory_ParHeckeCap_lowUni_mul_toBlocks___26eb00577d1d
