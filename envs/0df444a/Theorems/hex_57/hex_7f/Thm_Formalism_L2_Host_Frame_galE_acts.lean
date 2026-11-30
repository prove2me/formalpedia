-- Prove2me | Theorems.hex_57.hex_7f.Thm_Formalism_L2_Host_Frame_galE_acts
-- name    : Formalism.L2.Host.Frame.galE_acts
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:34:59.24805+00:00
-- url     : https://prove2.me/theorems/577f47f3-5df4-47a4-b333-d14ceb039624
-- title:
--   Frame: gal E acts
-- statement:
--   The Frame construction uses the gal E acts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/MemFIffReal.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/MemFIffReal.lean#L56-L58

import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_5e.hex_24.Def_Formalism_LocalToGlobal_UnitaryNorms_AdjoinCycZeta
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits
open Formalism.L2.Host.Frame
variable {R : Ranks} {H : Formalism.BasicNotions.Host R} (T : Frame H)

theorem Formalism.L2.Host.Frame.galE_acts (σ : H.E ≃ₐ[ℚ] H.E) :
    H.ActsAs (T.carry σ) (H.galE σ) := by sorry
