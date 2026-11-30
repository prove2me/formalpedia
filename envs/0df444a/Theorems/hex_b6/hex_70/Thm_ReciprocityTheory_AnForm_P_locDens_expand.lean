-- Prove2me | Theorems.hex_b6.hex_70.Thm_ReciprocityTheory_AnForm_P_locDens_expand
-- name    : ReciprocityTheory.AnForm.P.locDens_expand
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:56:05.745537+00:00
-- url     : https://prove2.me/theorems/b670a47a-8999-4b1e-b6de-0aa57d9747fe
-- title:
--   P: loc Dens expand
-- statement:
--   The P construction uses the loc Dens expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/MixedIntegralInclusionExclusion.lean#L13-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/MixedIntegralInclusionExclusion.lean#L13-L55

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_b7.hex_5b.Def_ReciprocityTheory_AnalyticForms_LeviForms_MixedIntegralInclusionExclusion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section

theorem ReciprocityTheory.AnForm.P.locDens_expand {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    (Θ : LocPot X) (P : Fin e → LocPot X) (hΘ : IsPotential A Θ) (hP : ∀ i, IsPotential A (P i))
    (j : Fin A.n) {y : Fin e → ℂ} (hy : y ∈ (A.chart j).target) :
    locDens A (fun i => P i + Θ.rsmul (-1)) j y =
      ∑ S : Finset (Fin e), (-1 : ℝ) ^ (e - S.card) *
        locDens A (fun i => if i ∈ S then P i else Θ) j y := by sorry
