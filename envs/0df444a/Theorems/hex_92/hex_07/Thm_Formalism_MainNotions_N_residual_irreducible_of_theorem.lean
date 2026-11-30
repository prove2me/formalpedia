-- Prove2me | Theorems.hex_92.hex_07.Thm_Formalism_MainNotions_N_residual_irreducible_of_theorem
-- name    : Formalism.MainNotions.N.residual_irreducible_of_theorem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T20:22:43.716559+00:00
-- url     : https://prove2.me/theorems/9207998c-2a2f-4f8c-b38f-a082575d4182
-- title:
--   N: residual irreducible of theorem
-- statement:
--   The N construction uses the residual irreducible of theorem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/ResidualIrreducibleOfTheorem.lean#L101-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/ResidualIrreducibleOfTheorem.lean#L101-L198

import Definitions.hex_8d.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleRankR
import Definitions.hex_8d.hex_37.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_IrreducibilityOfTheoremThree
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_da.hex_20.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleOfTheorem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open NumberField IsDedekindDomain

theorem Formalism.MainNotions.N.residual_irreducible_of_theorem (D : D7) (h3p : Formalism.MainNotions.ArithmeticCylinders.TheoremThreePrime D) (hAN : Formalism.MainNotions.SumRepresentations.adm5 D)
    (hBN : LitBNIrr (G D.host.E D.nd.Om)) (hrho : GlobalDatumResidualRepCondition D) (hdz : GlobalDatumDepthZeroCondition D) :
    ResidualIrreducibleRankR D := by sorry
