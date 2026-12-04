-- Prove2me | Theorems.hex_70.hex_9e.Thm_Formalism_MainNotions_DIV_Proofs_excSplit_of_g_mod
-- name    : Formalism.MainNotions.DIV.Proofs.excSplit_of_g_mod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:19:19.213512+00:00
-- url     : https://prove2.me/theorems/709e127f-e58a-587b-aaf7-31efbc4d4d41
-- title:
--   Proofs: exc Split of g mod
-- statement:
--   The Proofs construction uses the exc Split of g mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/ExcSplitOfGMod.lean#L26-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/ExcSplitOfGMod.lean#L26-L76

import Definitions.hex_fc.hex_37.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSl
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_8c.hex_5c.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ExcSplitOfGMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs
open Formalism.BasicNotions

theorem Formalism.MainNotions.DIV.Proofs.excSplit_of_g_mod {D : D7} (L : SizeData₂ D) (hg : ∀ i, D.host.g i % LevelStarExponents.condE D = 1) :
    Formalism.MainNotions.J.ExcSplit L := by sorry
