-- Prove2me | Theorems.hex_9d.hex_a0.Thm_GroundTheory_Global_Quadratic_card_quotient_under
-- name    : GroundTheory.Global.Quadratic.card_quotient_under
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:09:21.480009+00:00
-- url     : https://prove2.me/theorems/9da0fb99-5784-5d6c-b6ac-440c8d3ce8b4
-- title:
--   Quadratic: card quotient under
-- statement:
--   The Quadratic construction uses the card quotient under property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticLegendre.lean#L178-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticLegendre.lean#L178-L180

import Mathlib
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
import Theorems.hex_4e.hex_33.Thm_GroundTheory_Global_Cyclotomic_card_quotient_under

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Module
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
open RationalSymbol
variable (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]
omit [Algebra.IsQuadraticExtension ℚ K]

theorem GroundTheory.Global.Quadratic.card_quotient_under : Nat.card (𝓞 ℚ ⧸ w.asIdeal.under (𝓞 ℚ)) = prime v := by sorry
