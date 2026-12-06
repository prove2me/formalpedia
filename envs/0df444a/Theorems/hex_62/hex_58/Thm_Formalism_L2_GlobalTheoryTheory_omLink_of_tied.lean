-- Prove2me | Theorems.hex_62.hex_58.Thm_Formalism_L2_GlobalTheoryTheory_omLink_of_tied
-- name    : Formalism.L2.GlobalTheoryTheory.omLink_of_tied
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:29:50.700908+00:00
-- url     : https://prove2.me/theorems/6258128b-12a6-5492-a763-9f58184e9a99
-- title:
--   Global Theory Theory: om Link of tied
-- statement:
--   The Global Theory Theory construction uses the om Link of tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/LinkTiesOm.lean#L80-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/LinkTiesOm.lean#L80-L136

import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_a0.hex_67.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesOm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory NumberField

theorem Formalism.L2.GlobalTheoryTheory.omLink_of_tied {D : D7} {δ : ℂ} (h : OmegaCompatible D δ) : OmLink D (TaylorLogMetric.tor0 D D.host.ccK δ) := by sorry
