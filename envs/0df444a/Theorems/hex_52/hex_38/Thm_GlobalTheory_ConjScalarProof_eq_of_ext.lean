-- Prove2me | Theorems.hex_52.hex_38.Thm_GlobalTheory_ConjScalarProof_eq_of_ext
-- name    : GlobalTheory.ConjScalarProof.eq_of_ext
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:05:28.702053+00:00
-- url     : https://prove2.me/theorems/52383f3a-191f-57c0-9829-7ccb71a1921c
-- title:
--   Conj Scalar Proof: eq of ext
-- statement:
--   The Conj Scalar Proof construction uses the eq of ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjugateDatumLiftScalarOfInnerProductFormula.lean#L61-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjugateDatumLiftScalarOfInnerProductFormula.lean#L61-L66

import Definitions.hex_26.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ConjScalarAtOf
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_d1.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearSection
import Definitions.hex_6e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLiftFormsFiniteGroupAction
import Definitions.hex_a8.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicLiftDatumOfConjugateLiftDatumStatement
import Definitions.hex_72.hex_54.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointConjugateThetaLiftEqVectorValuedLiftStatement
import Definitions.hex_3c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClassSumInnerEqSumVectorThetaLiftsStatement
import Definitions.hex_81.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsScalarInnerProductFormulaUnitCoefficientStatement
import Definitions.hex_7f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateDatumLiftScalarOfInnerProductFormula
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ConjScalarProof
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}

theorem GlobalTheory.ConjScalarProof.eq_of_ext {V : HSp D} {c : CoefA V} (hc : c.Is) {H : HMod (Bridge.Gf V → c.W)} (hinj : Function.Injective H.e) {z z' : H.H}
    (h : ∀ x w, inner ℂ (c.ext (H.e z) x) w = inner ℂ (c.ext (H.e z') x) w) : z = z' := by sorry
