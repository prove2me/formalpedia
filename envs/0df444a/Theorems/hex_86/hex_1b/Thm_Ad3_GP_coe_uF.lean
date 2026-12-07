-- Prove2me | Theorems.hex_86.hex_1b.Thm_Ad3_GP_coe_uF
-- name    : Ad3.GP.coe_uF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:20.225744+00:00
-- url     : https://prove2.me/theorems/861be12d-ccc1-503a-abc2-c885c785af56
-- title:
--   GP: coe u F
-- statement:
--   The GP construction uses the coe u F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/EulerProducts/GaugeC.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/EulerProducts/GaugeC.lean#L16-L16

import Definitions.hex_c2.hex_df.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_EulerProducts_GenStable
import Definitions.hex_33.hex_1d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_EulerProducts_GaugeC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel RestrictedProduct
open Ad3 Ad3.GP

theorem Ad3.GP.coe_uF (v : Pl) (a : (𝔸[ℚ])ˣ) : ((uF v a : (Qv v)ˣ) : Qv v) = (a : 𝔸[ℚ]).2 v := by sorry

attribute [defeq] Ad3.GP.coe_uF
