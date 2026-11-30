-- Prove2me | Theorems.hex_d0.hex_1e.Thm_Formalism_L2_Pj_hT_lat_mem
-- name    : Formalism.L2.Pj.hT_lat_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:30:31.412788+00:00
-- url     : https://prove2.me/theorems/d01e7c98-7140-5f01-9790-27fb85030cd6
-- title:
--   Pj: h T lat mem
-- statement:
--   The Pj construction uses the h T lat mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/HostInt.lean#L65-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/HostInt.lean#L65-L86

import Mathlib
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField Formalism.BasicNotions FractionalIdeal
open scoped Pointwise
attribute [local instance] Formalism.L2.Pj.instStarHermitianHost

theorem Formalism.L2.Pj.hT_lat_mem (D : D7) (j : ℕ) {v w : (D.sp.W j).V} (hv : v ∈ latW D j) (hw : w ∈ latW D j) :
    (D.sp.W j).hT v w ∈ NAA D := by sorry
