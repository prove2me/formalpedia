-- Prove2me | Theorems.hex_c6.hex_6c.Thm_GlobalTheory_T_upperLevel_trivial_definite_noContraction
-- name    : GlobalTheory.T.upperLevel_trivial_definite_noContraction
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:08:47.688012+00:00
-- url     : https://prove2.me/theorems/c66c7c43-6463-5c3e-8161-e1ba8437af13
-- title:
--   T: upper Level trivial definite no Contraction
-- statement:
--   The T construction uses the upper Level trivial definite no Contraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UpperLevelTrivialDefiniteNoContractionStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UpperLevelTrivialDefiniteNoContractionStatement.lean#L9-L10

import Mathlib
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpperLevelTrivialDefiniteNoContraction
import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_57.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpperLevelTrivialDefiniteNoContractionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.upperLevel_trivial_definite_noContraction : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : DataX E r) (G : Subgroup (GL (Fin r) E)) (g : ℕ), GlobalTheory.IndefiniteRowSideFullHecke.SmallUnipotentElements.IsTotallySplitPrime E g → 3 * r < g → (∀ γ ∈ G, IsUStab X.Gm X.L' γ) → (∀ γ ∈ G, GlobalTheory.IndefiniteRowSideFullHecke.SmallUnipotentElements.IsUnipotentModOver X.L' g γ) → (X.p0 = 0 ∨ X.p0 = r) → ∀ x ∈ X.dom, GlobalTheory.IndefiniteRowSideFullHecke.SmallUnipotentElements.NoContraction X x → ∀ γ ∈ G, γ = 1 := by sorry
