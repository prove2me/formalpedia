-- Prove2me | Theorems.hex_4a.hex_c9.Thm_Formalism_MainNotions_HeightShare_nrm_eq
-- name    : Formalism.MainNotions.HeightShare.nrm_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:59:56.603245+00:00
-- url     : https://prove2.me/theorems/4ac949c6-7c5b-5119-b9b2-7a7a7576ade5
-- title:
--   Height Share: nrm eq
-- statement:
--   The Height Share construction uses the nrm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HeightShare.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HeightShare.lean#L24-L25

import Mathlib
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_7e.hex_dc.Def_Formalism_SharpRestriction_Divisibility_HeightShare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.HeightShare
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.BasicNotions
variable {F : Type} [Field F] [NumberField F] [StarRing F]

theorem Formalism.MainNotions.HeightShare.nrm_eq (A : HLat F) (v : InfinitePlace F) (x : A.V) :
    nrm A v x = Real.sqrt (nsq A v (coordC A v x)) := by sorry
