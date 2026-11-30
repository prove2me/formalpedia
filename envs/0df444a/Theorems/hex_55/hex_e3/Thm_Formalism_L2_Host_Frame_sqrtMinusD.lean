-- Prove2me | Theorems.hex_55.hex_e3.Thm_Formalism_L2_Host_Frame_sqrtMinusD
-- name    : Formalism.L2.Host.Frame.sqrtMinusD
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:28:41.328835+00:00
-- url     : https://prove2.me/theorems/55e38a94-c1ad-40bd-8dfb-f7c7fd4e4ad1
-- title:
--   Frame: sqrt Minus D
-- statement:
--   The Frame construction uses the sqrt Minus D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/MemFIffReal.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/MemFIffReal.lean#L47-L48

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

theorem Formalism.L2.Host.Frame.sqrtMinusD : T.ι (T.j H.sqrtMinusD) = Complex.I * (Real.sqrt H.d : ℂ) := by sorry
