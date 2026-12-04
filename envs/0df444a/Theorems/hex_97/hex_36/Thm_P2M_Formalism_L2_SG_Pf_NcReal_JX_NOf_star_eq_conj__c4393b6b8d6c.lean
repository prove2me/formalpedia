-- Prove2me | Theorems.hex_97.hex_36.Thm_P2M_Formalism_L2_SG_Pf_NcReal_JX_NOf_star_eq_conj__c4393b6b8d6c
-- name    : P2M_Formalism_L2_SG_Pf_NcReal_JX_NOf_star_eq_conj__c4393b6b8d6c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:17:33.757483+00:00
-- url     : https://prove2.me/theorems/9736beee-0573-5bdc-b99e-233f2c2ac4b6
-- title:
--   P2 M Formalism L2 SG Pf Nc Real JX NOf star eq conj  c4393b6b8d6c: P2 M Formalism L2 SG Pf Nc Real JX NOf star eq conj  c4393b6b8d6c
-- statement:
--   The P2 M Formalism L2 SG Pf Nc Real JX NOf star eq conj  c4393b6b8d6c construction uses the P2 M Formalism L2 SG Pf Nc Real JX NOf star eq conj  c4393b6b8d6c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/StarEqConj.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/StarEqConj.lean#L18-L20

import Mathlib
import Definitions.hex_d1.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GpHerm
import Definitions.hex_4d.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibFibT
import Definitions.hex_b6.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_StarEqConj
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.NOf
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem P2M_Formalism_L2_SG_Pf_NcReal_JX_NOf_star_eq_conj__c4393b6b8d6c (t : D.host.E) : star t = D.host.conj t := by sorry

alias «Formalism».«L2».«SG».«Pf».«NcReal».«JX».«NOf».«star_eq_conj'» := P2M_Formalism_L2_SG_Pf_NcReal_JX_NOf_star_eq_conj__c4393b6b8d6c
