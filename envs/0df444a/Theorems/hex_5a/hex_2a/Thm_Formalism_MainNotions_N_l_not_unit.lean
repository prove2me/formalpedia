-- Prove2me | Theorems.hex_5a.hex_2a.Thm_Formalism_MainNotions_N_l_not_unit
-- name    : Formalism.MainNotions.N.l_not_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:14:13.199901+00:00
-- url     : https://prove2.me/theorems/5a2ae259-0406-4123-9683-3b66fb9879d7
-- title:
--   N: l not unit
-- statement:
--   The N construction uses the l not unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/ResidualIrreducibleRankR.lean#L14-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/ResidualIrreducibleRankR.lean#L14-L27

import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_8d.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleRankR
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
open scoped Pointwise

theorem Formalism.MainNotions.N.l_not_unit (D : D7) (a : D.nd.Loc) : ¬ IsUnit ((D.nd.l a : ℕ) : D.nd.O a) := by sorry
