-- Prove2me | Theorems.hex_62.hex_c2.Thm_GlobalTheory_ParHeckeSource_key_mem
-- name    : GlobalTheory.ParHeckeSource.key_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:52:05.672153+00:00
-- url     : https://prove2.me/theorems/62c23015-6bab-579d-85e5-ba9091d279ea
-- title:
--   Par Hecke Source: key mem
-- statement:
--   The Par Hecke Source construction uses the key mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LowerDiagonalBlockAsGLMemIntegralGeneralLinear.lean#L178-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LowerDiagonalBlockAsGLMemIntegralGeneralLinear.lean#L178-L204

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

theorem GlobalTheory.ParHeckeSource.key_mem {j' : GL (A ⊕ D) k} (hj : j' ∈ parahoric k A D) {E T : GL D k} (hE : E ∈ KO k D)
    (hEj : E.val = j'.val.toBlocks₂₂) (hT : IsIntM (T⁻¹).val) (h12 : IsIntM (j'.val.toBlocks₁₂ * T.val)) :
    (dg A (E * T))⁻¹ * (j' * dg A T) ∈ parahoric k A D := by sorry
