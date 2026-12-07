-- Prove2me | Theorems.hex_cc.hex_68.Thm_GlobalTheory_RowTest_term_datum_mem_range
-- name    : GlobalTheory.RowTest.term_datum_mem_range
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:44:47.341006+00:00
-- url     : https://prove2.me/theorems/cc68b5c9-ec8b-5076-b81b-31a448aba777
-- title:
--   Row Test: term datum mem range
-- statement:
--   The Row Test construction uses the term datum mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnfoldedFlipTensorValuesMemCoeffField.lean#L16-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnfoldedFlipTensorValuesMemCoeffField.lean#L16-L32

import Mathlib
import Definitions.hex_b7.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OppositePathLocalTotalTensorMemCoefficientFieldStatement
import Definitions.hex_5f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MovedTensorFactorMemCoeffFieldStatement
import Definitions.hex_c3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatIntegrandFlippedTensorLocallyConstantCompactStatement
import Definitions.hex_2f.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralUnfoldingVariablesMemFieldRangeStatement
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_46.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldedFlipTensorValuesMemCoeffField
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest Formalism.IndefR.WeilFull GlobalTheory.RowClaim
open MeasureTheory GlobalTheory.SplitFlip GlobalTheory.SplitWeil
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.RowTest

theorem GlobalTheory.RowTest.term_datum_mem_range : ∀ {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} (ch : Choice R) (large₂ : SizeData₂ D) (F : Face D A) (CF b : ℝ), HidaSetting large₂ R F → ch.Is → ch.AtScale CF b → ch.FieldOK → ∀ (t : T) (Φ : ch.G.Datum), ch.S.SumOK t Φ → ∀ β ∈ ch.S.supp t Φ, ∀ (w : locPl ch.G t) X Y, (ch.S.term t Φ β w).datum X Y ∈ Set.range D.what₂.embLL := by sorry
