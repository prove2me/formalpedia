-- Prove2me | Theorems.hex_88.hex_b1.Thm_UpperTheory_Reformulated_B_Qi4_extendPt
-- name    : UpperTheory.Reformulated.B.Qi4.extendPt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:06:46.698512+00:00
-- url     : https://prove2.me/theorems/88b15ec1-15be-4f57-a8da-6b03c6eccdb7
-- title:
--   Qi4: extend Pt
-- statement:
--   The Qi4 construction uses the extend Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExtendPt.lean#L3-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExtendPt.lean#L3-L48

import Mathlib
import Definitions.hex_9f.hex_49.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExtendPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qi4.extendPt :
    ∀ (O Λ T K : Type) [inst : CommRing O] [inst_1 : CommRing Λ] [inst_2 : CommRing T]
    [inst_3 : Field K] [IsAlgClosed K] [inst_5 : Algebra O Λ] [inst_6 : Algebra O T] [inst_7 : Algebra Λ T]
    [IsScalarTower O Λ T] [inst_9 : Algebra O K] [Algebra.IsIntegral Λ T] (P : Ideal T) (y : Λ →ₐ[O] K),
    Ideal.comap (Algebra.algebraMap Λ T) P ≤ RingHom.ker y →
      ∃ (x : T →ₐ[O] K),
        P ≤ RingHom.ker x ∧ ∀ (a : Λ), (x : T → K) ((Algebra.algebraMap Λ T : Λ → T) a) = (y : Λ → K) a := by sorry
