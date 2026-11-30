-- Prove2me | Theorems.hex_cc.hex_35.Thm_UpperTheory_V_Pa_pl_props
-- name    : UpperTheory.V.Pa.pl_props
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:22:14.766562+00:00
-- url     : https://prove2.me/theorems/cc35644f-4a0f-40ee-bf8a-821b9a29af47
-- title:
--   Pa: pl props
-- statement:
--   The Pa construction uses the pl props property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SeparableMatrixStability/PlProps.lean#L33-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SeparableMatrixStability/PlProps.lean#L33-L116

import Definitions.hex_cb.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_SecondSelmerSpanBoundAtAllLevels
import Definitions.hex_5a.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ResNormal
import Mathlib
import Definitions.hex_a1.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_PlProps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa

theorem UpperTheory.V.Pa.pl_props :
    ∀ (l : ℕ) [Fact l.Prime] (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] (H : Subgroup Γ) [H.Normal], IsOpen (H : Set Γ) → (PL l H).Normal ∧ IsClosed (PL l H : Set Γ) ∧ PL l H ≤ H ∧ (∀ U : OpenNormalSubgroup Γ, PL l H ≤ U.toSubgroup ↔ ∀ h ∈ H, ∃ e : ℕ, h ^ l ^ e ∈ U) ∧ (PL l H = ⊥ ↔ IsProL l H) ∧ PL l H = proLResOf l H := by sorry
