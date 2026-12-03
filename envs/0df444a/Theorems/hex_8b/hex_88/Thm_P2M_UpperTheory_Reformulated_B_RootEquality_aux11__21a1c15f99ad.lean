-- Prove2me | Theorems.hex_8b.hex_88.Thm_P2M_UpperTheory_Reformulated_B_RootEquality_aux11__21a1c15f99ad
-- name    : P2M_UpperTheory_Reformulated_B_RootEquality_aux11__21a1c15f99ad
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T21:31:25.567688+00:00
-- url     : https://prove2.me/theorems/8b88e647-ca91-506a-94a8-ae6d990159e7
-- title:
--   P2 M Upper Theory Reformulated B Root Equality aux11  21a1c15f99ad: P2 M Upper Theory Reformulated B Root Equality aux11  21a1c15f99ad
-- statement:
--   The P2 M Upper Theory Reformulated B Root Equality aux11  21a1c15f99ad construction uses the P2 M Upper Theory Reformulated B Root Equality aux11  21a1c15f99ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/RootEquality.lean#L1225-L1263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/RootEquality.lean#L1225-L1263

import Mathlib
import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_9d.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CoboundaryCriterion
import Definitions.hex_4a.hex_f9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RootEquality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_RootEquality_aux11__21a1c15f99ad.{u_1, u_2} :
    ∀ {F : Type u_1} {Ω : Type u_2} [inst : Field F] [@NumberField F inst] [inst_2 : Field Ω]
      [inst_3 :
        @Algebra F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
          (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))]
      (A : @ValuationSubring Ω inst_2) {σ τ : @UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3},
      @Membership.mem (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3) (Set (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3))
          (@Set.instMembership (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3))
          (@UpperTheory.Reformulated.B.RootEquality.Inertia F Ω inst inst_2 inst_3 A) σ →
        @Membership.mem (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3) (Set (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3))
            (@Set.instMembership (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3))
            (@UpperTheory.Reformulated.B.RootEquality.Inertia F Ω inst inst_2 inst_3 A) τ →
          @Membership.mem (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3) (Set (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3))
            (@Set.instMembership (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3))
            (@UpperTheory.Reformulated.B.RootEquality.Inertia F Ω inst inst_2 inst_3 A)
            (@HMul.hMul (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3) (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
              (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
              (@instHMul (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                (@MulOne.toMul (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                  (@MulOneClass.toMulOne (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                    (@Monoid.toMulOneClass (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                      (@DivInvMonoid.toMonoid (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                        (@Group.toDivInvMonoid (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                          (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                            (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))
                            inst_3)))))))
              σ τ) := by sorry

alias «UpperTheory».«Reformulated».«B».«RootEquality».«aux11».«» := P2M_UpperTheory_Reformulated_B_RootEquality_aux11__21a1c15f99ad
