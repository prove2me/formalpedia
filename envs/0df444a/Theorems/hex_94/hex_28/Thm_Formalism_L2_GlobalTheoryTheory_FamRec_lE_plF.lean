-- Prove2me | Theorems.hex_94.hex_28.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_lE_plF
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.lE_plF
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T17:19:32.216224+00:00
-- url     : https://prove2.me/theorems/9428c39c-c945-5484-9788-89db36ed1959
-- title:
--   Fam Rec: l E pl F
-- statement:
--   The Fam Rec construction uses the l E pl F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L32-L35

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters

theorem Formalism.L2.GlobalTheoryTheory.FamRec.lE_plF (D : D7) (w : D.what₂.places.Pl) :
    LChain2.lE (plF D w) = SizeData₂.lwP w * (D.what₂.places.ramIdx w : ℝ) := by sorry
