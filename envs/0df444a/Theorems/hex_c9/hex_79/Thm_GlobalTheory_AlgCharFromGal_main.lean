-- Prove2me | Theorems.hex_c9.hex_79.Thm_GlobalTheory_AlgCharFromGal_main
-- name    : GlobalTheory.AlgCharFromGal.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:19:40.016522+00:00
-- url     : https://prove2.me/theorems/c9799ce8-b03b-5b2a-a560-f6b4dd25375e
-- title:
--   Alg Char From Gal: main
-- statement:
--   The Alg Char From Gal construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgebraicCharacterOfAdm.lean#L16-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgebraicCharacterOfAdm.lean#L16-L40

import Mathlib
import Definitions.hex_e2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JumpDictCrysAtOfWeights
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_19.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisAdmissibleIffRepPureAvatar
import Definitions.hex_aa.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraicCharacterOfAdm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.AlgCharFromGal

theorem GlobalTheory.AlgCharFromGal.main : ∀ D : D7, SumRepresentations.adm2 D → GlobalTheory.JumpDictionaryFoundation.AlgebraicCharacter_at D := by sorry
