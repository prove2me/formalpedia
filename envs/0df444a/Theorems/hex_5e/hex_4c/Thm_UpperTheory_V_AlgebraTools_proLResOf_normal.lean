-- Prove2me | Theorems.hex_5e.hex_4c.Thm_UpperTheory_V_AlgebraTools_proLResOf_normal
-- name    : UpperTheory.V.AlgebraTools.proLResOf_normal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:17:17.16868+00:00
-- url     : https://prove2.me/theorems/5e4c2aec-ae7d-574b-87ed-cddae59849b8
-- title:
--   Algebra Tools: pro LRes Of normal
-- statement:
--   The Algebra Tools construction uses the pro LRes Of normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ResNormal.lean#L69-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ResNormal.lean#L69-L96

import Mathlib
import Definitions.hex_e8.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ProfDefs
import Definitions.hex_5a.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ResNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter UpperTheory.V.AlgebraTools
open scoped TensorProduct

theorem UpperTheory.V.AlgebraTools.proLResOf_normal :
    ∀ (l : ℕ) [Fact l.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (H : Subgroup G) [H.Normal], IsClosed (H : Set G) →
      (proLResOf l H).Normal ∧ IsClosed (proLResOf l H : Set G) ∧ proLResOf l H ≤ H ∧
      ∀ (O : OpenNormalSubgroup G), proLResOf l H ≤ O.toSubgroup → ∀ h ∈ H, ∃ k : ℕ, h ^ l ^ k ∈ O.toSubgroup := by sorry
