-- Prove2me | Theorems.hex_98.hex_67.Thm_GlobalTheory_TwistChoice_GoodPack_psiOk
-- name    : GlobalTheory.TwistChoice.GoodPack.psiOk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:43:51.596287+00:00
-- url     : https://prove2.me/theorems/986794b4-77d0-58ab-952d-f39940520d62
-- title:
--   Good Pack: psi Ok
-- statement:
--   The Good Pack construction uses the psi Ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L538-L543
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L538-L543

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

theorem GlobalTheory.TwistChoice.GoodPack.psiOk {I : TwIn D} {p : TwPack D} (h : GoodPack I p) :
    BlochKatoReduction.Gen.PsiOk p.1 (AvRec D) p.2.1 p.2.2.1 p.2.2.2 := by sorry
