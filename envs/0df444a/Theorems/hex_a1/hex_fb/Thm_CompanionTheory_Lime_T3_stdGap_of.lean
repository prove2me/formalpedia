-- Prove2me | Theorems.hex_a1.hex_fb.Thm_CompanionTheory_Lime_T3_stdGap_of
-- name    : CompanionTheory.Lime.T3.stdGap_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T16:43:57.817629+00:00
-- url     : https://prove2.me/theorems/a1fbdea2-5f18-5aee-9ec1-03dc0c78471c
-- title:
--   T3: std Gap of
-- statement:
--   The T3 construction uses the std Gap of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/OrbitDecayEstimates/CurveDerivativeDecay/KFiniteWordBoundIndefUnitary.lean#L204-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/OrbitDecayEstimates/CurveDerivativeDecay/KFiniteWordBoundIndefUnitary.lean#L204-L219

import Definitions.hex_0f.hex_f9.Def_Development_WeilBound_CoreStatements_BranchingTraces_HeBranching
import Definitions.hex_64.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EquivSigLamOfIsDS
import Definitions.hex_f0.hex_a6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsLowK
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_e1.hex_b8.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_KFiniteWordBoundIndefUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset ReciprocityTheory.ChartRestriction.DS
open scoped InnerProductSpace
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.T3

theorem CompanionTheory.Lime.T3.stdGap_of {m : ℕ} {ε : Fin m → Bool} {lam : Fin m → ℝ} (hm : 1 ≤ m) (hl : Formalism.QuantumDeterminants.IsHCParam lam) {h : ℝ}
    (hg : Formalism.QuantumDeterminants.GapAtLeast ε lam h) (hh : 2 * (m : ℝ) ^ 3 + 1 ≤ h) : StdGap ε lam := by sorry
