-- Prove2me | Theorems.hex_52.hex_eb.Thm_GlobalTheory_T_unitary_admissible_completely_reducible
-- name    : GlobalTheory.T.unitary_admissible_completely_reducible
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:35:54.906137+00:00
-- url     : https://prove2.me/theorems/52ebde37-4149-52f5-a044-e13c0f612035
-- title:
--   T: unitary admissible completely reducible
-- statement:
--   The T construction uses the unitary admissible completely reducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAdmissibleCompletelyReducibleStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAdmissibleCompletelyReducibleStatement.lean#L7-L8

import Mathlib
import Definitions.hex_53.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdmissibleCompletelyReducible
import Mathlib
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
import Definitions.hex_54.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdmissibleCompletelyReducibleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ThK.SplitInv
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitary_admissible_completely_reducible : ∀ (H : Type) [Group H] (G₀ : Subgroup H) (S : Submodule ℂ (H → ℂ)) (𝒦 : Set (Subgroup H)), RStable G₀ S → SmAdm G₀ S 𝒦 → Unitary G₀ S → CompRed G₀ S := by sorry
