-- Prove2me | Theorems.hex_77.hex_99.Thm_Formalism_MainNotions_N_irreducibility_of_theorem_three
-- name    : Formalism.MainNotions.N.irreducibility_of_theorem_three
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:43:06.45085+00:00
-- url     : https://prove2.me/theorems/779996d2-7be7-5f7d-b2b6-f95d1817a7fa
-- title:
--   N: irreducibility of theorem three
-- statement:
--   The N construction uses the irreducibility of theorem three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/IrreducibilityOfTheoremThree.lean#L74-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/IrreducibilityOfTheoremThree.lean#L74-L95

import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_8d.hex_37.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_IrreducibilityOfTheoremThree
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

theorem Formalism.MainNotions.N.irreducibility_of_theorem_three (D : D7) (h33 : Formalism.MainNotions.ArithmeticCylinders.PointsLemma D) (hBN : LitBNIrr (G D.host.E D.nd.Om))
    (hc : GlobalDatumRegularity D) : Formalism.MainNotions.SumRepresentations.At.IrreducibilityParameter D.nd D.naut := by sorry
