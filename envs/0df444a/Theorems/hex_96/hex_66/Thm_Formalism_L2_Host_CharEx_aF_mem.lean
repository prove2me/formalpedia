-- Prove2me | Theorems.hex_96.hex_66.Thm_Formalism_L2_Host_CharEx_aF_mem
-- name    : Formalism.L2.Host.CharEx.aF_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:04:18.529642+00:00
-- url     : https://prove2.me/theorems/96660356-d4fc-4054-9133-86620926a076
-- title:
--   Char Ex: a F mem
-- statement:
--   The Char Ex construction uses the a F mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharExHost.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharExHost.lean#L28-L29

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
variable {L : Type} [Field L] [NumberField L] (F : Type) [Field F] [NumberField F] [Algebra F L]

theorem Formalism.L2.Host.CharEx.aF_mem (v : HeightOneSpectrum (𝓞 F)) (k : Fˣ) : (aF F v k : Ideles L) ∈ unitF (L := L) F := by sorry
