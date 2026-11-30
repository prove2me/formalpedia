-- Prove2me | Theorems.hex_75.hex_ff.Thm_Formalism_MainNotions_DoubleDerivativeSmoothness_ddSmooth_of
-- name    : Formalism.MainNotions.DoubleDerivativeSmoothness.ddSmooth_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:53:50.227113+00:00
-- url     : https://prove2.me/theorems/75ff4576-2c34-5e74-b1e0-70f50e3bc2af
-- title:
--   Double Derivative Smoothness: dd Smooth of
-- statement:
--   The Double Derivative Smoothness construction uses the dd Smooth of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/KfinOfMemLowKSub.lean#L74-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/KfinOfMemLowKSub.lean#L74-L83

import Definitions.hex_cd.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PairOfInputs
import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_2d.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_SmoothVectorsTranslateUnitary
import Definitions.hex_76.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KfinOfMemLowKSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.MainNotions Formalism.MainNotions.DoubleDerivativeSmoothness
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.BridgeLemma₄
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem Formalism.MainNotions.DoubleDerivativeSmoothness.ddSmooth_of [CompleteSpace H] (hKS : Formalism.MainNotions.DiscreteSeriesInnerProducts.KFinSmooth) {ε : Fin (2 * r + k + 1) → Bool}
    {lam : Fin (2 * r + k + 1) → ℝ} {σ : Mx k r → (H →L[ℂ] H)} {w0 : H} (hσ : IsDSHpk k r ε lam σ)
    (hw0 : IsLowUnitH k r ε lam σ w0) : DDSmoothAt σ w0 := by sorry
