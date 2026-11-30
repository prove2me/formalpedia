-- Prove2me | Theorems.hex_9d.hex_af.Thm_ReciprocityTheory_AnForm_R_constSec_map_res
-- name    : ReciprocityTheory.AnForm.R.constSec_map_res
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:28:05.75522+00:00
-- url     : https://prove2.me/theorems/9daf62b4-399d-5846-a641-56f98df0bae4
-- title:
--   R: const Sec map res
-- statement:
--   The R construction uses the const Sec map res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/WGermB.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/WGermB.lean#L15-L18

import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOfChartIdeal
import Definitions.hex_68.hex_22.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_WGermB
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

theorem ReciprocityTheory.AnForm.R.constSec_map_res {S : Scheme.{0}} (s : S ⟶ Spec (.of ℂ)) {U V : S.Opens} (h : V ≤ U) (c : ℂ) :
    S.presheaf.map (homOfLE h).op (constSec s U c) = constSec s V c := by sorry
