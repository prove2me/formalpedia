-- Prove2me | Theorems.hex_95.hex_89.Thm_Formalism_IndefR_ModelConjugation_lowKSub_kStable
-- name    : Formalism.IndefR.ModelConjugation.lowKSub_kStable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:51:38.431062+00:00
-- url     : https://prove2.me/theorems/95899fbc-2a2c-54a2-96ff-d780f2e074bf
-- title:
--   Model Conjugation: low KSub k Stable
-- statement:
--   The Model Conjugation construction uses the low KSub k Stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ModelConjugation.lean#L77-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ModelConjugation.lean#L77-L85

import Mathlib
import Definitions.hex_2b.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ZuckermanTensor_DiscreteSeriesHolds
import Definitions.hex_93.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_HarishChandraMultiplicityBound
import Definitions.hex_da.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_LowestKType
import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_68.hex_e7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_WeylBridge
import Definitions.hex_0e.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_ModelConjugation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped InnerProductSpace ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.ModelConjugation
open PI.ZuckTensorWork
variable {n : ℕ}

theorem Formalism.IndefR.ModelConjugation.lowKSub_kStable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ε : Fin n → Bool) (lam : Fin n → ℝ)
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) :
    Formalism.MainNotions.S.IsKStableOn ε σ (Formalism.MainNotions.S.lowKSub ε lam σ) := by sorry
