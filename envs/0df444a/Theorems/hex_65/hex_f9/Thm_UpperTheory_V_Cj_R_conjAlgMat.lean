-- Prove2me | Theorems.hex_65.hex_f9.Thm_UpperTheory_V_Cj_R_conjAlgMat
-- name    : UpperTheory.V.Cj.R.conjAlgMat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:26:39.722087+00:00
-- url     : https://prove2.me/theorems/65f91105-0340-5aea-af01-7f30801967ec
-- title:
--   R: conj Alg Mat
-- statement:
--   The R construction uses the conj Alg Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConjugateRepresentations/ConjugateCuspidalReps/MapInfChar.lean#L196-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConjugateRepresentations/ConjugateCuspidalReps/MapInfChar.lean#L196-L252

import Definitions.hex_cd.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_ConjugateCuspidalReps_IsConjRepRefl
import Definitions.hex_63.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_ExistsTens
import Definitions.hex_78.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_CxGrpComp
import Definitions.hex_53.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_AlgIrr
import Definitions.hex_f1.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_DualIff
import Definitions.hex_91.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_MsetSep
import Definitions.hex_a7.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_ConjugateCuspidalReps_MapInfChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.WeylC UpperTheory.V.Af UpperTheory.V.Lit.Bor
open UpperTheory UpperTheory.V UpperTheory.V.Cj UpperTheory.V.Cj.R
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]

theorem UpperTheory.V.Cj.R.conjAlgMat : ConjAlgMat := by sorry
