-- Prove2me | Theorems.hex_5a.hex_34.Thm_Formalism_L2_Host_Frame_sQ_sqrt_d
-- name    : Formalism.L2.Host.Frame.sQ_sqrt_d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:31:15.957666+00:00
-- url     : https://prove2.me/theorems/5a34ba93-ec4c-587d-8926-199cea750b55
-- title:
--   Frame: s Q sqrt d
-- statement:
--   The Frame construction uses the s Q sqrt d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/MemFIffReal.lean#L100-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/MemFIffReal.lean#L100-L101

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

theorem Formalism.L2.Host.Frame.sQ_sqrt_d (g : R.GG) (x : H.EQ) (hx : (x : Qb) ∈ sqrts (-(H.d : ℤ))) :
    T.sQ g x = (((g.1.2 : ℤˣ) : ℤ) : Qb) * x := by sorry
