-- Prove2me | Theorems.hex_a8.hex_fe.Thm_Formalism_L2_Host_CharEx_unrQ_unit
-- name    : Formalism.L2.Host.CharEx.unrQ_unit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T08:12:57.913486+00:00
-- url     : https://prove2.me/theorems/a8fe2bf8-4a91-5332-a9b1-bbe52a82a85f
-- title:
--   Char Ex: unr Q unit
-- statement:
--   The Char Ex construction uses the unr Q unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharExEta.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharExEta.lean#L30-L33

import Definitions.hex_a8.hex_f3.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExHost
import Definitions.hex_25.hex_5d.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExEta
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
variable (L : Type) [Field L] [NumberField L]
variable {L}

theorem Formalism.L2.Host.CharEx.unrQ_unit (c : HeightOneSpectrum (𝓞 L) → ℂˣ) {u : Ideles L} (hu : u ∈ unitIdeles L) : unrQ L c u = 1 := by sorry
