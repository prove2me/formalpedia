-- Prove2me | Theorems.hex_b1.hex_13.Thm_ReciprocityTheory_AnForm_R_WData_t2Space
-- name    : ReciprocityTheory.AnForm.R.WData.t2Space
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:28:26.175134+00:00
-- url     : https://prove2.me/theorems/b11360bb-a70e-5e88-b2ec-339e55fa9ff0
-- title:
--   WData: t2 Space
-- statement:
--   The WData construction uses the t2 Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/WeightedSieveThreeParameter.lean#L11-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/WeightedSieveThreeParameter.lean#L11-L49

import Definitions.hex_bf.hex_39.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ContinuousOnOfCharts
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOfChartIdeal
import Definitions.hex_20.hex_53.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_WeightedSieveThreeParameter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}

theorem ReciprocityTheory.AnForm.R.WData.t2Space (w : WData P D hP) : T2Space w.M := by sorry
