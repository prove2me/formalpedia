-- Prove2me | Theorems.hex_99.hex_07.Thm_Formalism_MainNotions_J_rank_at_place_eq_of_surjective
-- name    : Formalism.MainNotions.J.rank_at_place_eq_of_surjective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:10:29.665999+00:00
-- url     : https://prove2.me/theorems/990741cd-a978-568e-a685-589ffeff04d6
-- title:
--   J: rank at place eq of surjective
-- statement:
--   The J construction uses the rank at place eq of surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/NandDIVb.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/NandDIVb.lean#L32-L36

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

theorem Formalism.MainNotions.J.rank_at_place_eq_of_surjective {D : D7} (L : SizeData₂ D) (hM : RankMj D) (w : D.what₂.places.Pl)
    (h : ThetaOnto D (D.what₂.muTw w)) : ∀ j ∈ SizeData₂.lifts D, L.zeroSpaceRankAtPlace j w = D.what₂.D0 := by sorry
