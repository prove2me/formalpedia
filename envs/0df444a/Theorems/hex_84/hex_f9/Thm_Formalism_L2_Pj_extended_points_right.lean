-- Prove2me | Theorems.hex_84.hex_f9.Thm_Formalism_L2_Pj_extended_points_right
-- name    : Formalism.L2.Pj.extended_points_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:39:50.039084+00:00
-- url     : https://prove2.me/theorems/84f950f2-1d60-577a-b277-57d331f5a191
-- title:
--   Pj: extended points right
-- statement:
--   The Pj construction uses the extended points right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ExtendedPointBaseChange.lean#L80-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ExtendedPointBaseChange.lean#L80-L81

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

theorem Formalism.L2.Pj.extended_points_right (la : HeightOneSpectrum (𝓞 B.KO)) (y : E.Pt' la) :
    (xplus X E hM).pt66 la (.inr y) = E.extendedPointBaseChange la y := by sorry
