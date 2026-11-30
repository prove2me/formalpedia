-- Prove2me | Theorems.hex_a7.hex_cd.Thm_GlobalTheory_PadicTop_algebraMap_mem_fracB
-- name    : GlobalTheory.PadicTop.algebraMap_mem_fracB
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:28:25.052908+00:00
-- url     : https://prove2.me/theorems/a7cdbba5-37a6-574a-beb0-4d9ed073f020
-- title:
--   Padic Top: algebra Map mem frac B
-- statement:
--   The Padic Top construction uses the algebra Map mem frac B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DvrFiniteOverPadicTopologiesExist.lean#L102-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DvrFiniteOverPadicTopologiesExist.lean#L102-L109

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

theorem GlobalTheory.PadicTop.algebraMap_mem_fracB {ϖ : O'} {i : ℕ} {x : O'} :
    algebraMap O' (FractionRing O') x ∈ fracB ϖ i ↔ ϖ ^ i ∣ x := by sorry
