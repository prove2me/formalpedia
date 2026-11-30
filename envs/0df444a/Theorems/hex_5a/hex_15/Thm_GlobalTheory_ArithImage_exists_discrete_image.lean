-- Prove2me | Theorems.hex_5a.hex_15.Thm_GlobalTheory_ArithImage_exists_discrete_image
-- name    : GlobalTheory.ArithImage.exists_discrete_image
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:39:19.944037+00:00
-- url     : https://prove2.me/theorems/5a151304-0820-5976-9105-b5a82e71133e
-- title:
--   Arith Image: exists discrete image
-- statement:
--   The Arith Image construction uses the exists discrete image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsDiscreteArithGroupImageRealUnitary.lean#L75-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsDiscreteArithGroupImageRealUnitary.lean#L75-L82

import Mathlib
import Definitions.hex_aa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProbabilityMeasureAutQuotientNormalized
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIntMulIntegral
import Definitions.hex_2e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDiscreteArithGroupImageRealUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MeasureTheory Topology Matrix NumberField ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume
open scoped ENNReal
open GlobalTheory GlobalTheory.ArithImage
open GlobalTheory.PeterssonCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)

theorem GlobalTheory.ArithImage.exists_discrete_image : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r), ∃ Λ : Subgroup (RealGrp X), (∀ s, s ∈ Λ ↔ ∃ γ ∈ X.Γ, lact γ (baseFr X) = frameOf X s) ∧ ∃ W ∈ 𝓝 (1 : RealGrp X), ∀ w ∈ Λ, w ∈ W → w = 1 := by sorry
