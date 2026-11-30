-- Prove2me | Theorems.hex_cd.hex_ab.Thm_Formalism_L2_Pj_comp_refl_eq
-- name    : Formalism.L2.Pj.comp_refl_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:01:48.981722+00:00
-- url     : https://prove2.me/theorems/cdab3cb0-c777-5428-895c-1c2057923674
-- title:
--   Pj: comp refl eq
-- statement:
--   The Pj construction uses the comp refl eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/MapRingEquivTransApply.lean#L104-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/MapRingEquivTransApply.lean#L104-L105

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

theorem Formalism.L2.Pj.comp_refl_eq {K : Type} [Field K] (σ : K →+* ℂ) : σ.comp (RingEquiv.refl K).toRingHom = σ := by sorry
