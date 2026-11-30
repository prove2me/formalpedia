-- Prove2me | Theorems.hex_cf.hex_76.Thm_Formalism_L2_iV_injective
-- name    : Formalism.L2.iV_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T18:16:21.946368+00:00
-- url     : https://prove2.me/theorems/cf769de1-7836-51ea-bb02-9172eaa55b8e
-- title:
--   L2: i V injective
-- statement:
--   The L2 construction uses the i V injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverThm.lean#L45-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverThm.lean#L45-L58

import Definitions.hex_33.hex_93.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_HeckeStdTwOfStd
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Module Module.End
open Formalism Formalism.L2
variable {D : D7} {M : MtFam D}

theorem Formalism.L2.iV_injective (B : NLocBase D M) (j : ℕ) (w : D.what₂.places.Pl) : Function.Injective (B.iV j w) := by sorry
