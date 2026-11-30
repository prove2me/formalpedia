-- Prove2me | Theorems.hex_4f.hex_c4.Thm_GlobalTheory_T_algebraic_character_of_adm
-- name    : GlobalTheory.T.algebraic_character_of_adm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:16:59.861246+00:00
-- url     : https://prove2.me/theorems/4fc48e1d-5fe9-59c2-8ee6-dabc63cd36d1
-- title:
--   T: algebraic character of adm
-- statement:
--   The T construction uses the algebraic character of adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgebraicCharacterOfAdmStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgebraicCharacterOfAdmStatement.lean#L7-L8

import Mathlib
import Definitions.hex_aa.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraicCharacterOfAdm
import Definitions.hex_e2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JumpDictCrysAtOfWeights
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_fa.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraicCharacterOfAdmStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.algebraic_character_of_adm : ∀ D : D7, SumRepresentations.adm2 D → GlobalTheory.JumpDictionaryFoundation.AlgebraicCharacter_at D := by sorry
