-- Prove2me | Theorems.hex_6c.hex_59.Thm_GlobalTheory_T_rationalForm_coordinates_coeff_mem_coefficientField
-- name    : GlobalTheory.T.rationalForm_coordinates_coeff_mem_coefficientField
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:10:53.823963+00:00
-- url     : https://prove2.me/theorems/6c59f605-0b5c-542d-8abb-5fea4e131218
-- title:
--   T: rational Form coordinates coeff mem coefficient Field
-- statement:
--   The T construction uses the rational Form coordinates coeff mem coefficient Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RationalFormCoordinatesCoeffMemCoefficientFieldStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RationalFormCoordinatesCoeffMemCoefficientFieldStatement.lean#L9-L10

import Mathlib
import Definitions.hex_00.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalFormCoordinatesCoeffMemCoefficientField
import Mathlib
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalFormCoordinatesCoeffMemCoefficientFieldStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rationalForm_coordinates_coeff_mem_coefficientField : ∀ {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} (ch : Choice R) (large₂ : SizeData₂ D) (F : Face D A), HidaSetting large₂ R F → ch.Is → ch.FieldOK → ∀ (t : T) (x : A.fam.amb.FR t) (y : FinPt ch.G (.grid 0 D.R.m)) m, MvPolynomial.coeff m (ch.S.formC t (R.jX t x) y).1 ∈ Set.range D.what₂.embLL := by sorry
