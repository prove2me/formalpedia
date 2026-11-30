-- Prove2me | Theorems.hex_7d.hex_df.Thm_Formalism_MainNotions_BridgeLemma_closed_second_part_of_estimates
-- name    : Formalism.MainNotions.BridgeLemma.closed_second_part_of_estimates
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:48:50.470834+00:00
-- url     : https://prove2.me/theorems/7ddfcd30-b7f7-540b-a342-a2837d42d6d5
-- title:
--   Bridge Lemma: closed second part of estimates
-- statement:
--   The Bridge Lemma construction uses the closed second part of estimates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L180-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L180-L185

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf

theorem Formalism.MainNotions.BridgeLemma.closed_second_part_of_estimates
    (hS : ∀ A : ℝ, 1 ≤ A → ∃ (n₀ : ℕ) (C₀ : ℝ), ∀ Cb ≥ C₀, ∀ D : Formalism.BasicNotions.D7,
      (adm1 D ∧ adm6 D ∧ adm8 D) → DiscreteSeriesDecayBound D → LocalProjectorRealPlace D → StepsB n₀ A Cb) : ClosedFormProjectorBound := by sorry
