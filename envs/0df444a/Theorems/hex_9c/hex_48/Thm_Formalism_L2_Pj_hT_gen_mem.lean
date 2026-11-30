-- Prove2me | Theorems.hex_9c.hex_48.Thm_Formalism_L2_Pj_hT_gen_mem
-- name    : Formalism.L2.Pj.hT_gen_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:30:26.72367+00:00
-- url     : https://prove2.me/theorems/9c489306-17f4-5060-b339-e00e1e26d8b5
-- title:
--   Pj: h T gen mem
-- statement:
--   The Pj construction uses the h T gen mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/HostInt.lean#L54-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/HostInt.lean#L54-L63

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

theorem Formalism.L2.Pj.hT_gen_mem (D : D7) (j : ℕ) {a b : D.host.E} (ha : a ∈ D.host.AA) (hb : b ∈ D.host.AA)
    {x y : (D.sp.W j).V} (hx : x ∈ (D.sp.W j).L0) (hy : y ∈ (D.sp.W j).L0) :
    (D.sp.W j).hT (a • x) (b • y) ∈ NAA D := by sorry
