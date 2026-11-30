-- Prove2me | Theorems.hex_9e.hex_ee.Thm_Formalism_L2_Host_CharEx_infDiag_mem
-- name    : Formalism.L2.Host.CharEx.infDiag_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:06:13.578094+00:00
-- url     : https://prove2.me/theorems/9eee522a-4211-4248-be3c-cba238df4efa
-- title:
--   Char Ex: inf Diag mem
-- statement:
--   The Char Ex construction uses the inf Diag mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharExHost.lean#L61-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharExHost.lean#L61-L71

import Definitions.hex_85.hex_89.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExGen
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_a8.hex_f3.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExHost
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.L2.Host.CharEx
variable {L : Type} [Field L] [NumberField L]

theorem Formalism.L2.Host.CharEx.infDiag_mem (k : Lˣ) : infDiag k ∈ unitIdeles L := by sorry
