-- Prove2me | Theorems.hex_c3.hex_4b.Thm_Formalism_MainNotions_DIV_Inh_PJ_forces_Mlat
-- name    : Formalism.MainNotions.DIV.Inh.PJ_forces_Mlat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:18:50.545319+00:00
-- url     : https://prove2.me/theorems/c34b2ca8-25b9-54dc-9bbe-12c9ba8a9c92
-- title:
--   Inh: PJ forces Mlat
-- statement:
--   The Inh construction uses the PJ forces Mlat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/WeightAlgebra.lean#L61-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/WeightAlgebra.lean#L61-L73

import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_66.hex_1c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightFamilies
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions

theorem Formalism.MainNotions.DIV.Inh.PJ_forces_Mlat {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : WeightAlgebra.PJ D B P j) (w : WeightFamilies.Wt D j)
    (h : Subsingleton (B.Cusp j (WeightAlgebra.wadd w w))) (F : B.Cusp j w) : F ∈ B.Mlat j w := by sorry
