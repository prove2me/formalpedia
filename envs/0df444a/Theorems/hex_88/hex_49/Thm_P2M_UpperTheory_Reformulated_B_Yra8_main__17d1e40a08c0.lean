-- Prove2me | Theorems.hex_88.hex_49.Thm_P2M_UpperTheory_Reformulated_B_Yra8_main__17d1e40a08c0
-- name    : P2M_UpperTheory_Reformulated_B_Yra8_main__17d1e40a08c0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:54:16.067632+00:00
-- url     : https://prove2.me/theorems/8849004f-43bf-56fc-8e26-0ea920699e49
-- title:
--   P2 M Upper Theory Reformulated B Yra8 main  17d1e40a08c0: P2 M Upper Theory Reformulated B Yra8 main  17d1e40a08c0
-- statement:
--   The P2 M Upper Theory Reformulated B Yra8 main  17d1e40a08c0 construction uses the P2 M Upper Theory Reformulated B Yra8 main  17d1e40a08c0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsTailMore.lean#L3-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsTailMore.lean#L3-L24

import Mathlib
import Definitions.hex_3c.hex_a1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailMore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_Yra8_main__17d1e40a08c0.{u_1, u_2} :
    ∀ {R : Type u_1} {ι : Type u_2} [inst : CommRing R] (s : Finset ι) (e : ι → ℕ) (g : ι → Polynomial R) (c : ι → R),
      (∀ (i : ι), (g i).natDegree ≤ (1 : ℕ)) →
        (∀ (i : ι), (g i).coeff (1 : ℕ) = c i) →
          (∏ i ∈ s, g i ^ e i).natDegree ≤ ∑ i ∈ s, e i ∧ (∏ i ∈ s, g i ^ e i).coeff (∑ i ∈ s, e i) = ∏ i ∈ s, c i ^ e i := by sorry

alias «UpperTheory».«Reformulated».«B».«Yra8».«main».«» := P2M_UpperTheory_Reformulated_B_Yra8_main__17d1e40a08c0
