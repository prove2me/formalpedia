-- Prove2me | Theorems.hex_79.hex_36.Thm_Formalism_MainNotions_LocalOrbitGerms_Meas_measurePreserving_of_card
-- name    : Formalism.MainNotions.LocalOrbitGerms.Meas.measurePreserving_of_card
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:45:22.64536+00:00
-- url     : https://prove2.me/theorems/793689f3-4c56-5385-8a5f-156597f6d0f6
-- title:
--   Meas: measure Preserving of card
-- statement:
--   The Meas construction uses the measure Preserving of card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LocalOrbitGerms.lean#L181-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LocalOrbitGerms.lean#L181-L258

import Definitions.hex_b9.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermExpansionMatrixFunction
import Definitions.hex_14.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EqZeroOfIdealCompact
import Definitions.hex_b4.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelQuotientFinite
import Definitions.hex_8b.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AddedBlockKernelSupport
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_f8.hex_ea.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_IsIntOfLatOfLe
import Definitions.hex_4f.hex_0f.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_MulInvBlockDiagApplySameBlock
import Definitions.hex_e6.hex_91.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_ExistsContinuousLowerUpperEntry
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalOrbitGerms
open Formalism.MainNotions.LocalOrbitGerms.Meas
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Type} [AddCommGroup E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [SigmaFinite μ] [μ.IsAddLeftInvariant]

theorem Formalism.MainNotions.LocalOrbitGerms.Meas.measurePreserving_of_card (ρ : ι → ℕ) (N : ℕ) : ∀ (g : (ι → E) → ι → E), Measurable g →
    (∀ i x x', (∀ j, ρ j < ρ i → x j = x' j) → g x i = g x' i) →
    (∀ x i, N ≤ ρ i → g x i = 0) →
    ∃ e : (ι → E) ≃ᵐ (ι → E), (∀ x, e x = x + g x) ∧
      MeasurePreserving e (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by sorry
