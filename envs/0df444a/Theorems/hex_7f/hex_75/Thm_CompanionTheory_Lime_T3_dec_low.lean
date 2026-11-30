-- Prove2me | Theorems.hex_7f.hex_75.Thm_CompanionTheory_Lime_T3_dec_low
-- name    : CompanionTheory.Lime.T3.dec_low
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:45:55.961136+00:00
-- url     : https://prove2.me/theorems/7f753813-5f1a-5884-a5b9-bd83249b2943
-- title:
--   T3: dec low
-- statement:
--   The T3 construction uses the dec low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/OrbitDecayEstimates/CurveDerivativeDecay/IntegrableOfDec.lean#L72-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/OrbitDecayEstimates/CurveDerivativeDecay/IntegrableOfDec.lean#L72-L138

import Definitions.hex_e1.hex_b8.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_KFiniteWordBoundIndefUnitary
import Definitions.hex_ab.hex_b4.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_OneLeHsG
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_ba.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CoefDec
import Definitions.hex_da.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigZeroDecay
import Definitions.hex_88.hex_9e.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_IntegrableOfDec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset MeasureTheory Formalism.REAL Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.T3
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem CompanionTheory.Lime.T3.dec_low {m N : ℕ} {ε : Fin m → Bool} {lam : Fin m → ℝ} {π : Matrix (Fin m) (Fin m) ℂ → (H →L[ℂ] H)} (hm : 1 ≤ m)
    (hmN : m ≤ N) (hl : Formalism.QuantumDeterminants.IsHCParam lam) (hDS : IsDS ε lam π)
    (hg : Formalism.QuantumDeterminants.GapAtLeast ε lam (200 * (N : ℝ) ^ 3)) {v : H} (hv : v ∈ lowKSub ε lam π) (hv1 : ‖v‖ = 1)
    {A : ℕ} (hA1 : 1 ≤ A) (hA : A ≤ 12 * N ^ 2) (g : UJ ε) :
    ‖⟪v, π (uMat g) v⟫_ℂ‖ ≤ (Real.exp 1 * Real.sqrt m) ^ A * (nG g)⁻¹ ^ A := by sorry
