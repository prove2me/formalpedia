-- Prove2me | Theorems.hex_78.hex_e2.Thm_UpperTheory_Reformulated_B_Ra3_one_alg
-- name    : UpperTheory.Reformulated.B.Ra3.one_alg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:52.793776+00:00
-- url     : https://prove2.me/theorems/78e23329-10ca-47d3-9b47-33f7e495ce4f
-- title:
--   Ra3: one alg
-- statement:
--   The Ra3 construction uses the one alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/OneAlg.lean#L4-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/OneAlg.lean#L4-L86

import Mathlib
import Definitions.hex_8b.hex_b6.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_OneAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

open Polynomial

theorem UpperTheory.Reformulated.B.Ra3.one_alg :
    ∀ (R S : Type) [inst : CommRing R] [IsDomain R]
    [inst_2 : CommRing S] [IsDomain S] [inst_4 : Algebra R S],
    Function.Injective (⇑(Algebra.algebraMap R S) : R → S) →
      ∀ (x : S),
        Function.Surjective (⇑(Polynomial.aeval x) : Polynomial R → S) →
          IsAlgebraic R x →
            ∀ (c : S),
              c ≠ (0 : S) →
                ∃ (b : R),
                  b ≠ (0 : R) ∧
                    ∀ (K : Type) [inst_5 : Field K] [IsAlgClosed K] (y : R →+* K),
                      (y : R → K) b ≠ (0 : K) →
                        ∃ (ξ : S →+* K), ξ.comp (Algebra.algebraMap R S) = y ∧ (ξ : S → K) c ≠ (0 : K) := by sorry
