-- Prove2me | Theorems.hex_4b.hex_48.Thm_Formalism_L2_Host_CharEx_deltaExists_of
-- name    : Formalism.L2.Host.CharEx.deltaExists_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:35:22.702382+00:00
-- url     : https://prove2.me/theorems/4b48b08c-7901-55c5-bfa2-9e7ce2fd3440
-- title:
--   Char Ex: delta Exists of
-- statement:
--   The Char Ex construction uses the delta Exists of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharExHost.lean#L175-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharExHost.lean#L175-L218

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
variable {R : Formalism.BasicNotions.Ranks} {H : Formalism.BasicNotions.Host R}

theorem Formalism.L2.Host.CharEx.deltaExists_of (hD : DivExtC) (hO : OpenUnits H.E) {p : ℕ} {Φ : Ideles H.E →* ℂˣ} (hq : DeltaQ (H := H) p Φ) :
    DeltaExists (H := H) p := by sorry
