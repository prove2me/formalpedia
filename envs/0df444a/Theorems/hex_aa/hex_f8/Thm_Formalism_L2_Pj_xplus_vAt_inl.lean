-- Prove2me | Theorems.hex_aa.hex_f8.Thm_Formalism_L2_Pj_xplus_vAt_inl
-- name    : Formalism.L2.Pj.xplus_vAt_inl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:41:30.735962+00:00
-- url     : https://prove2.me/theorems/aaf8b040-0a17-5e7b-921d-b3ea0f89f1cf
-- title:
--   Pj: xplus v At inl
-- statement:
--   The Pj construction uses the xplus v At inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ExtendedPointBaseChange.lean#L71-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ExtendedPointBaseChange.lean#L71-L72

import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_7d.hex_3f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExtendedPointBaseChange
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra NumberField IsDedekindDomain
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (E : PtExt X) (hM : IntAtExt X E)

theorem Formalism.L2.Pj.xplus_vAt_inl (la : HeightOneSpectrum (𝓞 B.KO)) (y : X.Pt la) (F : X.Forms) :
    (xplus X E hM).vAt la (.inl y) F = X.vAt la y F := by sorry
