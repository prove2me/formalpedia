-- Prove2me | Theorems.hex_59.hex_0b.Thm_P2M_Formalism_MainNotions_BridgeLemma_StepsC__of_last_c58922f2e77b
-- name    : P2M_Formalism_MainNotions_BridgeLemma_StepsC__of_last_c58922f2e77b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:57:42.001671+00:00
-- url     : https://prove2.me/theorems/590bc7c6-4eaa-5915-8f2a-67ad540994eb
-- title:
--   P2 M Formalism Main Notions Bridge Lemma Steps C  of last c58922f2e77b: P2 M Formalism Main Notions Bridge Lemma Steps C  of last c58922f2e77b
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma Steps C  of last c58922f2e77b construction uses the P2 M Formalism Main Notions Bridge Lemma Steps C  of last c58922f2e77b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L1052-L1059
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L1052-L1059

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

theorem P2M_Formalism_MainNotions_BridgeLemma_StepsC__of_last_c58922f2e77b : ∃ C₃ : ℝ, ∀ (D : Formalism.BasicNotions.D7) (n₀ : ℕ) (A Cb C cb c₁ A₂ cε C₁ : ℝ), 1 ≤ n₀ → C₃ ≤ C →
    adm2 D → Conclusion2 D n₀ A Cb → StepsC'' n₀ A C cb c₁ A₂ cε C₁ → StepsC' n₀ A C cb c₁ A₂ cε C₁ := by sorry

alias «Formalism».«MainNotions».«BridgeLemma».«StepsC'_of_last» := P2M_Formalism_MainNotions_BridgeLemma_StepsC__of_last_c58922f2e77b
