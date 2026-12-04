-- Prove2me | Theorems.hex_b4.hex_f9.Thm_GlobalTheory_TwistChoice_ReadsAt_samePlace
-- name    : GlobalTheory.TwistChoice.ReadsAt.samePlace
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:43:48.543665+00:00
-- url     : https://prove2.me/theorems/b4f90fe2-7349-5d1c-beaa-0578dde6d77a
-- title:
--   Reads At: same Place
-- statement:
--   The Reads At construction uses the same Place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L501-L502
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L501-L502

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

theorem GlobalTheory.TwistChoice.ReadsAt.samePlace {i i' : D.ntw.Tw} {b b' : Bool} {w : D.what₂.places.Pl} (h : ReadsAt i b w) (h' : ReadsAt i' b' w) :
    SamePlace i b i' b' := by sorry
