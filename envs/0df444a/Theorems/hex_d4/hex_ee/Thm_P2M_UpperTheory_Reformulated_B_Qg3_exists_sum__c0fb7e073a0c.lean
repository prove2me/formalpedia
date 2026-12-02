-- Prove2me | Theorems.hex_d4.hex_ee.Thm_P2M_UpperTheory_Reformulated_B_Qg3_exists_sum__c0fb7e073a0c
-- name    : P2M_UpperTheory_Reformulated_B_Qg3_exists_sum__c0fb7e073a0c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:38:27.117679+00:00
-- url     : https://prove2.me/theorems/d4ee7016-e302-5327-bc40-c9d01551e99f
-- title:
--   P2 M Upper Theory Reformulated B Qg3 exists sum  c0fb7e073a0c: P2 M Upper Theory Reformulated B Qg3 exists sum  c0fb7e073a0c
-- statement:
--   The P2 M Upper Theory Reformulated B Qg3 exists sum  c0fb7e073a0c construction uses the P2 M Upper Theory Reformulated B Qg3 exists sum  c0fb7e073a0c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsSum.lean#L3-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsSum.lean#L3-L63

import Mathlib
import Definitions.hex_9a.hex_df.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_Qg3_exists_sum__c0fb7e073a0c.{u_1} :
    ∀ {G : Type u_1} [inst : Group G]
    [inst_1 : TopologicalSpace G] [IsTopologicalGroup G] [inst_3 : MeasurableSpace G] [BorelSpace G]
    (μ : MeasureTheory.Measure G) [MeasureTheory.IsFiniteMeasureOnCompacts μ] (K : Subgroup G),
    IsOpen (↑K : Set G) →
      IsCompact (↑K : Set G) →
        ∀ {S : Set G},
          IsCompact S →
            ∃ (T : Finset (G ⧸ K)) (r : G ⧸ K → G) (c : G ⧸ K → ℂ),
              ∀ (F : G → ℂ),
                (∀ (g k : G), k ∈ K → F (g * k) = F g) →
                  (∀ g ∉ S, F g = (0 : ℂ)) → ∫ (g : G), F g ∂μ = ∑ x ∈ T, c x * F (r x) := by sorry

alias «UpperTheory».«Reformulated».«B».«Qg3».«exists_sum».«» := P2M_UpperTheory_Reformulated_B_Qg3_exists_sum__c0fb7e073a0c
