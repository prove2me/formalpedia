-- Prove2me | Theorems.hex_7d.hex_6e.Thm_ReciprocityTheory_AnForm_R_WData_compactSpace
-- name    : ReciprocityTheory.AnForm.R.WData.compactSpace
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:27:42.701426+00:00
-- url     : https://prove2.me/theorems/7d6e8355-170c-52f1-ad80-c4d10c2b6aae
-- title:
--   WData: compact Space
-- statement:
--   The WData construction uses the compact Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/NormEvalLeOfVarsSubset.lean#L155-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/NormEvalLeOfVarsSubset.lean#L155-L162

import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOfChartIdeal
import Definitions.hex_f2.hex_44.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_NormEvalLeOfVarsSubset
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
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}

theorem ReciprocityTheory.AnForm.R.WData.compactSpace (w : WData P D hP) : CompactSpace w.M := by sorry
