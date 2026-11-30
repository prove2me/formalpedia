-- Prove2me | Theorems.hex_89.hex_9e.Thm_CompanionTheory_Lime_T3_dsigC_eq_actM
-- name    : CompanionTheory.Lime.T3.dsigC_eq_actM
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T16:43:43.307158+00:00
-- url     : https://prove2.me/theorems/899ef9de-49ac-5996-9a9e-fb3a5041d696
-- title:
--   T3: dsig C eq act M
-- statement:
--   The T3 construction uses the dsig C eq act M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/OrbitDecayEstimates/CurveDerivativeDecay/KFiniteWordBoundIndefUnitary.lean#L221-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/OrbitDecayEstimates/CurveDerivativeDecay/KFiniteWordBoundIndefUnitary.lean#L221-L243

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

theorem CompanionTheory.Lime.T3.dsigC_eq_actM {m : ℕ} {ε : Fin m → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : Matrix (Fin m) (Fin m) ℂ → (H →L[ℂ] H)} (hσ : IsURepOn (UJset ε) σ) (Y : Matrix (Fin m) (Fin m) ℂ)
    (x : smD ε σ) : PI.DSInfCharCap.dsigC ε σ Y x = ((actM (smE ε σ) Y x : smD ε σ) : H) := by sorry
