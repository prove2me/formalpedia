-- Prove2me | Theorems.hex_5f.hex_a4.Thm_GlobalTheory_Vert_Model_trdeg_fnFld_eq_relDim
-- name    : GlobalTheory.Vert.Model.trdeg_fnFld_eq_relDim
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:23:53.434112+00:00
-- url     : https://prove2.me/theorems/5fa47f97-13ee-5b92-ac55-3edf92013aa9
-- title:
--   Model: trdeg fn Fld eq rel Dim
-- statement:
--   The Model construction uses the trdeg fn Fld eq rel Dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelativeDimClosedImmersionProduct.lean#L18-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelativeDimClosedImmersionProduct.lean#L18-L37

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_91.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueFieldMapCompCongr
import Definitions.hex_4b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelFunctionFieldTrdegEqRelDimStatement
import Definitions.hex_47.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrdegCompositumLeStatement
import Definitions.hex_56.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackResidueFieldsGenerateStatement
import Definitions.hex_cd.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedImmersionResidueFieldSurjectiveStatement
import Definitions.hex_e4.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeDimClosedImmersionProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Model

theorem GlobalTheory.Vert.Model.trdeg_fnFld_eq_relDim : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Z Z₁ : GlobalTheory.Vert.Model O) (f : GlobalTheory.Vert.Model.Hom Z₁ Z), letI := f.fnMap.toAlgebra; Algebra.trdeg Z.fnFld Z₁.fnFld = f.relDim := by sorry
