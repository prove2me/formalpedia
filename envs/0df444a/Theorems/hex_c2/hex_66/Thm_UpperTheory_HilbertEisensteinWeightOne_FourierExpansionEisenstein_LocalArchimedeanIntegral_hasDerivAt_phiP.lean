-- Prove2me | Theorems.hex_c2.hex_66.Thm_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_LocalArchimedeanIntegral_hasDerivAt_phiP
-- name    : UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.LocalArchimedeanIntegral.hasDerivAt_phiP
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T15:30:37.94021+00:00
-- url     : https://prove2.me/theorems/c2663070-8c10-560e-ba22-b11956570fb4
-- title:
--   Local Archimedean Integral: has Deriv At phi P
-- statement:
--   The Local Archimedean Integral construction uses the has Deriv At phi P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/ArchimedeanIntegralHolds.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/ArchimedeanIntegralHolds.lean#L19-L25

import Definitions.hex_3e.hex_cf.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ArchInt
import Definitions.hex_28.hex_c9.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsArch
import Definitions.hex_87.hex_5c.Def_GroundTheory_GlobalFields_TateThesis_HeckeCharRayClass
import Definitions.hex_18.hex_7a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ArchimedeanIntegralHolds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Set Filter
open GroundTheory.Global GroundTheory.Global.IdeleGroup InfinitePlace InfinitePlace.Completion Formalism.L2.Host UpperTheory.V.Sd
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.LocalArchimedeanIntegral

theorem UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.LocalArchimedeanIntegral.hasDerivAt_phiP (y M : ℝ) {x : ℝ} (hx : x ≠ 0) : HasDerivAt (phiP y M) (y + M / x ^ 2) x := by sorry
