-- Prove2me | Theorems.hex_b1.hex_a4.Thm_GlobalTheory_TwistChoice_valuesIn_of_psiOk
-- name    : GlobalTheory.TwistChoice.valuesIn_of_psiOk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:43:24.634155+00:00
-- url     : https://prove2.me/theorems/b1a4ef34-1044-537e-9624-8695ca22091d
-- title:
--   Twist Choice: values In of psi Ok
-- statement:
--   The Twist Choice construction uses the values In of psi Ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L762-L771
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L762-L771

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : D7}
variable {D₀ D₁ : D7} {E₀ : IntegralHeckeForms.XD D₀} {E₁ : IntegralHeckeForms.XD D₁} {E : IntegralHeckeForms.XD D}

theorem GlobalTheory.TwistChoice.valuesIn_of_psiOk {p : TwPack D} {B : Finset (PlE D.host)} (h : BlochKatoReduction.Gen.PsiOk p.1 B p.2.1 p.2.2.1 p.2.2.2)
    (hz : ∃ z : D.what₂.LL, IsPrimitiveRoot z (D.ntw.l p.1 ^ p.2.2.1)) : ValuesIn p := by sorry
