-- Prove2me | Theorems.hex_83.hex_77.Thm_GlobalTheory_PadicTop_fracB_anti
-- name    : GlobalTheory.PadicTop.fracB_anti
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:31:30.409615+00:00
-- url     : https://prove2.me/theorems/837739c2-3708-4858-9fa0-b122143b25a6
-- title:
--   Padic Top: frac B anti
-- statement:
--   The Padic Top construction uses the frac B anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DvrFiniteOverPadicTopologiesExist.lean#L111-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DvrFiniteOverPadicTopologiesExist.lean#L111-L113

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_27.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrFiniteOverPadicTopologiesExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PadicTop
open IsLocalRing Topology
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop TopEx)
variable {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']

theorem GlobalTheory.PadicTop.fracB_anti (ϖ : O') {i j : ℕ} (h : i ≤ j) : fracB ϖ j ≤ fracB ϖ i := by sorry
