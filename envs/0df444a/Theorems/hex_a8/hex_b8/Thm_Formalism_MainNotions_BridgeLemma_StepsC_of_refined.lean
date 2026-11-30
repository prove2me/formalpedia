-- Prove2me | Theorems.hex_a8.hex_b8.Thm_Formalism_MainNotions_BridgeLemma_StepsC_of_refined
-- name    : Formalism.MainNotions.BridgeLemma.StepsC_of_refined
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T06:03:16.059771+00:00
-- url     : https://prove2.me/theorems/a8b83fd4-e642-4080-b62d-43dee89105aa
-- title:
--   Bridge Lemma: Steps C of refined
-- statement:
--   The Bridge Lemma construction uses the Steps C of refined property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L862-L900
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L862-L900

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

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
open Classical

theorem Formalism.MainNotions.BridgeLemma.StepsC_of_refined (cε C₁ c₁ A A₂ : ℝ) (hcε : 0 < cε) (hcε2 : cε ≤ 1 / 2) (hC₁ : 1 ≤ C₁) (hc₁ : 0 < c₁)
    (hA : 1 ≤ A) (hA₂ : 0 ≤ A₂) :
    ∃ C₀ : ℝ, ∀ (D : Formalism.BasicNotions.D7) (n₀ : ℕ) (C cb : ℝ), 1 ≤ n₀ → C₀ ≤ C → DiscreteSeriesDecayBound D →
      StepsC' n₀ A C cb c₁ A₂ cε C₁ → StepsC n₀ A C cb c₁ (A₂ + 1) := by sorry
