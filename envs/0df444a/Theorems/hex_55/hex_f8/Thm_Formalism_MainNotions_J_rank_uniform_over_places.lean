-- Prove2me | Theorems.hex_55.hex_f8.Thm_Formalism_MainNotions_J_rank_uniform_over_places
-- name    : Formalism.MainNotions.J.rank_uniform_over_places
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:00:53.723313+00:00
-- url     : https://prove2.me/theorems/55f8e13a-fec0-557f-8911-28357414621e
-- title:
--   J: rank uniform over places
-- statement:
--   The J construction uses the rank uniform over places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/NandDIVb.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/NandDIVb.lean#L68-L70

import Definitions.hex_49.hex_e4.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVa
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_ba.hex_50.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistedPlaces
import Definitions.hex_66.hex_69.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions

theorem Formalism.MainNotions.J.rank_uniform_over_places {D : D7} (L : SizeData₂ D) (hM : RankMj D) (h : ∀ μ, ThetaOnto D μ) : Formalism.MainNotions.TwistedPlaces.adm3 L := by sorry
