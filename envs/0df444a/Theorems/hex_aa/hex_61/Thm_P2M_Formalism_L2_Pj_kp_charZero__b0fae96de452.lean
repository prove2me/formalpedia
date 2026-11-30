-- Prove2me | Theorems.hex_aa.hex_61.Thm_P2M_Formalism_L2_Pj_kp_charZero__b0fae96de452
-- name    : P2M_Formalism_L2_Pj_kp_charZero__b0fae96de452
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:40:16.74383+00:00
-- url     : https://prove2.me/theorems/aa61bd03-7b85-50e4-bf7a-8babb7c7d77e
-- title:
--   P2 M Formalism L2 Pj kp char Zero  b0fae96de452: P2 M Formalism L2 Pj kp char Zero  b0fae96de452
-- statement:
--   The P2 M Formalism L2 Pj kp char Zero  b0fae96de452 construction uses the P2 M Formalism L2 Pj kp char Zero  b0fae96de452 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/SecPtRed.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/SecPtRed.lean#L43-L45

import Definitions.hex_9b.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormalizedValuationMul
import Definitions.hex_1a.hex_21.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtOrd
import Definitions.hex_86.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtRed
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
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {Xr : PJ D B P j} {la : HeightOneSpectrum (𝓞 B.KO)} {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData Xr ka wL wF}

theorem P2M_Formalism_L2_Pj_kp_charZero__b0fae96de452 : CharZero (Kp Xr la G.N) := by sorry

alias «Formalism».«L2».«Pj».«kp_charZero'» := P2M_Formalism_L2_Pj_kp_charZero__b0fae96de452
