-- Prove2me | Theorems.hex_ae.hex_fb.Thm_GlobalTheory_T_exists_mem_good_of_closedImmersions
-- name    : GlobalTheory.T.exists_mem_good_of_closedImmersions
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:03:10.080836+00:00
-- url     : https://prove2.me/theorems/aefbd2ea-200d-4cf0-a9eb-38c5bb03d229
-- title:
--   T: exists mem good of closed Immersions
-- statement:
--   The T construction uses the exists mem good of closed Immersions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGoodMemStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGoodMemStatement.lean#L8-L9

import Mathlib
import Definitions.hex_66.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodMem
import Mathlib
import Definitions.hex_ae.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSchemeOfThickenings
import Definitions.hex_f3.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageUpOpen
import Definitions.hex_85.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodMemStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_mem_good_of_closedImmersions : ∀ {Y₀ Y₁ Y₂ : Scheme.{0}} (i₁ : Y₀ ⟶ Y₁) (i₂ : Y₀ ⟶ Y₂) [IsClosedImmersion i₁] [Surjective i₁] [IsClosedImmersion i₂] [Surjective i₂] (x : Y₀), ∃ U ∈ GlobalTheory.FerrandPush.good i₁ i₂, x ∈ U := by sorry
