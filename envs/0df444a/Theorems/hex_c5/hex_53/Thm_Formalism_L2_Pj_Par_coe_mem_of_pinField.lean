-- Prove2me | Theorems.hex_c5.hex_53.Thm_Formalism_L2_Pj_Par_coe_mem_of_pinField
-- name    : Formalism.L2.Pj.Par.coe_mem_of_pinField
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:01:47.830682+00:00
-- url     : https://prove2.me/theorems/c5537fc1-4743-5183-8c9d-62247ba359eb
-- title:
--   Par: coe mem of pin Field
-- statement:
--   The Par construction uses the coe mem of pin Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/MapRingEquivTransApply.lean#L52-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/MapRingEquivTransApply.lean#L52-L58

import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_ProjectiveLattices_MapRingEquivTransApply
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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions MeasureTheory
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.L2.Pj.Par

theorem Formalism.L2.Pj.Par.coe_mem_of_pinField {Q Q' : Par D} (h : Q.PinField) (h' : Q'.PinField) (a : 𝓞 Q.c.F) :
    ((a : Q.c.F) : ℂ) ∈ Q'.c.F := by sorry
