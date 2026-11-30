-- Prove2me | Theorems.hex_a2.hex_c0.Thm_Formalism_MainNotions_G_GLWeightTheory_linf_adjoint_le_ellWt_highest
-- name    : Formalism.MainNotions.G.GLWeightTheory.linf_adjoint_le_ellWt_highest
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:37:57.849845+00:00
-- url     : https://prove2.me/theorems/a2c0ae8c-46d3-592e-a36f-54a2d6ed9298
-- title:
--   GLWeight Theory: linf adjoint le ell Wt highest
-- statement:
--   The GLWeight Theory construction uses the linf adjoint le ell Wt highest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LinfAdjointLeEllWtHighest.lean#L17-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LinfAdjointLeEllWtHighest.lean#L17-L47

import Definitions.hex_6e.hex_39.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LoweringSpanHighestComponentIntegral
import Definitions.hex_1f.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantDenominatorLinftyBound
import Definitions.hex_00.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LinfAdjointLeEllWtHighest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]

theorem Formalism.MainNotions.G.GLWeightTheory.linf_adjoint_le_ellWt_highest [NeZero n] [CharZero (KK O)] [FiniteDimensional (KK O) V] {E : GLOps n (KK O) V}
    {lam : Fin n → ℤ} {v : V} (hI : IsIrrHW E lam v) : linf (adjointEndAction E) ⊤ ≤ ellWt lam := by sorry
