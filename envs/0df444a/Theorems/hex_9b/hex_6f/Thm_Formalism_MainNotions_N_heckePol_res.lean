-- Prove2me | Theorems.hex_9b.hex_6f.Thm_Formalism_MainNotions_N_heckePol_res
-- name    : Formalism.MainNotions.N.heckePol_res
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T18:41:16.446262+00:00
-- url     : https://prove2.me/theorems/9b6f2562-7693-5796-99b3-2789f311efea
-- title:
--   N: hecke Pol res
-- statement:
--   The N construction uses the hecke Pol res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/ResidualIrreducibleRankR.lean#L48-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/ResidualIrreducibleRankR.lean#L48-L56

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

theorem Formalism.MainNotions.N.heckePol_res (D : D7) (a : D.nd.Loc) (x x' : D.nd.X a) (w : PlE D.host) :
    (heckePol D.nd a x w).map (IsLocalRing.residue (D.nd.O a)) =
      (heckePol D.nd a x' w).map (IsLocalRing.residue (D.nd.O a)) := by sorry
