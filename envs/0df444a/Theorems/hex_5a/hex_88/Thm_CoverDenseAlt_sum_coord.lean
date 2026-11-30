-- Prove2me | Theorems.hex_5a.hex_88.Thm_CoverDenseAlt_sum_coord
-- name    : CoverDenseAlt.sum_coord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:18:16.44354+00:00
-- url     : https://prove2.me/theorems/5a88edfa-e3e2-5ac2-a0ed-9fbff07012d3
-- title:
--   Cover Dense Alt: sum coord
-- statement:
--   The Cover Dense Alt construction uses the sum coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/SlopeMaxLeOfComparableMetric.lean#L21-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/SlopeMaxLeOfComparableMetric.lean#L21-L34

import Definitions.hex_e5.hex_fd.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_NormDegreeLeOfMetricBoundedMap
import Definitions.hex_af.hex_11.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_StandardHermitianBundleSemistable
import Definitions.hex_3f.hex_e1.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_SlopeMaxLeOfComparableMetric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Heights₂.Heights NumberField TensorProduct ComplexAt GlobalTheory.CompanionTheory.Ar Matrix
open scoped BigOperators ComplexOrder
open CoverDenseAlt
variable {K : Type} [Field K] [NumberField K]
omit [NumberField K]

theorem CoverDenseAlt.sum_coord {M : Type} [AddCommGroup M] [Module (𝓞 K) M] {r : ℕ}
    (b : Module.Basis (Fin r) (𝓞 K) M) (σ : K →+* ℂ) (y : Fibre σ (Fin r → 𝓞 K)) :
    ∑ a, ComplexAt.ofComplex σ (standardCoord K σ (Fin r) y a) ⊗ₜ[𝓞 K] b a =
      b.equivFun.symm.toLinearMap.lTensor (ComplexAt σ) y := by sorry
