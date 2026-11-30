-- Prove2me | Theorems.hex_83.hex_e1.Thm_UpperTheory_Reformulated_B_IntegerSpanGenerators_span_gen
-- name    : UpperTheory.Reformulated.B.IntegerSpanGenerators.span_gen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:31:13.705735+00:00
-- url     : https://prove2.me/theorems/83e1baad-f8df-5b55-8b6b-d656cbef77af
-- title:
--   Integer Span Generators: span gen
-- statement:
--   The Integer Span Generators construction uses the span gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IntegerSpanGenerators.lean#L593-L1746
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IntegerSpanGenerators.lean#L593-L1746

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_a5.hex_14.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FiltrationExponentBound
import Definitions.hex_1b.hex_96.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DivisibilityFiltration
import Definitions.hex_70.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegerSpanGenerators
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.IntegerSpanGenerators.span_gen :
    ∀ {G : Type} [inst : Group G] [inst_1 : TopologicalSpace G] {Qp K₀ K : Type} [inst_2 : Field Qp] [inst_3 : Field K₀]
      [inst_4 : Field K]
      [inst_5 :
        @Algebra Qp K₀ (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
          (@DivisionSemiring.toSemiring K₀ (@Semifield.toDivisionSemiring K₀ (@Field.toSemifield K₀ inst_3)))]
      [inst_6 :
        @Algebra Qp K (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
          (@DivisionSemiring.toSemiring K (@Semifield.toDivisionSemiring K (@Field.toSemifield K inst_4)))]
      [inst_7 :
        @Algebra K₀ K (@Semifield.toCommSemiring K₀ (@Field.toSemifield K₀ inst_3))
          (@DivisionSemiring.toSemiring K (@Semifield.toDivisionSemiring K (@Field.toSemifield K inst_4)))]
      [inst_8 :
        @IsScalarTower Qp K₀ K
          (@Algebra.toSMul Qp K₀ (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
            (@DivisionSemiring.toSemiring K₀ (@Semifield.toDivisionSemiring K₀ (@Field.toSemifield K₀ inst_3))) inst_5)
          (@Algebra.toSMul K₀ K (@Semifield.toCommSemiring K₀ (@Field.toSemifield K₀ inst_3))
            (@DivisionSemiring.toSemiring K (@Semifield.toDivisionSemiring K (@Field.toSemifield K inst_4))) inst_7)
          (@Algebra.toSMul Qp K (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
            (@DivisionSemiring.toSemiring K (@Semifield.toDivisionSemiring K (@Field.toSemifield K inst_4))) inst_6)]
      {B BdR : Type} [inst_9 : CommRing B] [inst_10 : CommRing BdR]
      [inst_11 :
        @Algebra Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
          (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_9))]
      [inst_12 :
        @Algebra K₀ B (@Semifield.toCommSemiring K₀ (@Field.toSemifield K₀ inst_3))
          (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_9))]
      [inst_13 :
        @IsScalarTower Qp K₀ B
          (@Algebra.toSMul Qp K₀ (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
            (@DivisionSemiring.toSemiring K₀ (@Semifield.toDivisionSemiring K₀ (@Field.toSemifield K₀ inst_3))) inst_5)
          (@Algebra.toSMul K₀ B (@Semifield.toCommSemiring K₀ (@Field.toSemifield K₀ inst_3))
            (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_9)) inst_12)
          (@Algebra.toSMul Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
            (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_9)) inst_11)]
      [inst_14 :
        @Algebra Qp BdR (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
          (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_10))]
      [inst_15 :
        @Algebra K₀ BdR (@Semifield.toCommSemiring K₀ (@Field.toSemifield K₀ inst_3))
          (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_10))]
      [inst_16 :
        @Algebra K BdR (@Semifield.toCommSemiring K (@Field.toSemifield K inst_4))
          (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_10))]
      [inst_17 :
        @IsScalarTower Qp K BdR
          (@Algebra.toSMul Qp K (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
            (@DivisionSemiring.toSemiring K (@Semifield.toDivisionSemiring K (@Field.toSemifield K inst_4))) inst_6)
          (@Algebra.toSMul K BdR (@Semifield.toCommSemiring K (@Field.toSemifield K inst_4))
            (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_10)) inst_16)
          (@Algebra.toSMul Qp BdR (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
            (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_10)) inst_14)]
      [inst_18 :
        @IsScalarTower K₀ K BdR
          (@Algebra.toSMul K₀ K (@Semifield.toCommSemiring K₀ (@Field.toSemifield K₀ inst_3))
            (@DivisionSemiring.toSemiring K (@Semifield.toDivisionSemiring K (@Field.toSemifield K inst_4))) inst_7)
          (@Algebra.toSMul K BdR (@Semifield.toCommSemiring K (@Field.toSemifield K inst_4))
            (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_10)) inst_16)
          (@Algebra.toSMul K₀ BdR (@Semifield.toCommSemiring K₀ (@Field.toSemifield K₀ inst_3))
            (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_10)) inst_15)]
      [inst_19 :
        @IsScalarTower Qp K₀ BdR
          (@Algebra.toSMul Qp K₀ (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
            (@DivisionSemiring.toSemiring K₀ (@Semifield.toDivisionSemiring K₀ (@Field.toSemifield K₀ inst_3))) inst_5)
          (@Algebra.toSMul K₀ BdR (@Semifield.toCommSemiring K₀ (@Field.toSemifield K₀ inst_3))
            (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_10)) inst_15)
          (@Algebra.toSMul Qp BdR (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
            (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_10)) inst_14)]
      {PD :
        @Formalism.WeaklyAdmissibleFiltrations.PeriodData G inst Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11
          inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19}
      {LL O : Type} [inst_20 : Field LL]
      [inst_21 :
        @Algebra Qp LL (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
          (@DivisionSemiring.toSemiring LL (@Semifield.toDivisionSemiring LL (@Field.toSemifield LL inst_20)))]
      [inst_22 : TopologicalSpace LL] [inst_23 : CommRing O]
      [inst_24 :
        @Algebra O LL (@CommRing.toCommSemiring O inst_23)
          (@DivisionSemiring.toSemiring LL (@Semifield.toDivisionSemiring LL (@Field.toSemifield LL inst_20)))]
      {v :
        @AddValuation LL (@DivisionRing.toRing LL (@Field.toDivisionRing LL inst_20)) (WithTop Rat)
          (@WithTop.linearOrderedAddCommMonoidWithTop Rat (@AddCommGroup.toAddCancelCommMonoid Rat Rat.addCommGroup)
            Rat.linearOrder Rat.instIsOrderedAddMonoid)}
      {n : Nat}
      (W :
        @Formalism.BasicNotions.LocWach G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10
          inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
          inst_22 v n)
      [@NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) n]
      [@IsDomain O (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23))],
      @Function.Injective O LL
          (@DFunLike.coe
            (@RingHom O LL
              (@Semiring.toNonAssocSemiring O (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
              (@Semiring.toNonAssocSemiring LL
                (@DivisionSemiring.toSemiring LL (@Semifield.toDivisionSemiring LL (@Field.toSemifield LL inst_20)))))
            O (fun (x : O) ↦ LL)
            (@RingHom.instFunLike O LL
              (@Semiring.toNonAssocSemiring O (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
              (@Semiring.toNonAssocSemiring LL
                (@DivisionSemiring.toSemiring LL (@Semifield.toDivisionSemiring LL (@Field.toSemifield LL inst_20)))))
            (@Algebra.algebraMap O LL (@CommRing.toCommSemiring O inst_23)
              (@DivisionSemiring.toSemiring LL (@Semifield.toDivisionSemiring LL (@Field.toSemifield LL inst_20)))
              inst_24)) →
        (∀ (x : LL),
            @LE.le (WithTop Rat) (@Preorder.toLE (WithTop Rat) (@WithTop.instPreorder Rat Rat.instPreorder))
                (@OfNat.ofNat (WithTop Rat) (nat_lit 0)
                  (@Zero.toOfNat0 (WithTop Rat)
                    (@WithTop.zero Rat (@MulZeroClass.toZero Rat (@instMulZeroClassOfSemiring Rat Rat.semiring)))))
                (@DFunLike.coe
                  (@AddValuation LL (@DivisionRing.toRing LL (@Field.toDivisionRing LL inst_20)) (WithTop Rat)
                    (@WithTop.linearOrderedAddCommMonoidWithTop Rat
                      (@AddCommGroup.toAddCancelCommMonoid Rat Rat.addCommGroup) Rat.linearOrder
                      Rat.instIsOrderedAddMonoid))
                  LL (fun (x : LL) ↦ WithTop Rat)
                  (@AddValuation.instFunLike LL (WithTop Rat) (@DivisionRing.toRing LL (@Field.toDivisionRing LL inst_20))
                    (@WithTop.linearOrderedAddCommMonoidWithTop Rat
                      (@AddCommGroup.toAddCancelCommMonoid Rat Rat.addCommGroup) Rat.linearOrder
                      Rat.instIsOrderedAddMonoid))
                  v x) →
              ∃ (o : O),
                @Eq LL
                  (@DFunLike.coe
                    (@RingHom O LL
                      (@Semiring.toNonAssocSemiring O (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                      (@Semiring.toNonAssocSemiring LL
                        (@DivisionSemiring.toSemiring LL
                          (@Semifield.toDivisionSemiring LL (@Field.toSemifield LL inst_20)))))
                    O (fun (x : O) ↦ LL)
                    (@RingHom.instFunLike O LL
                      (@Semiring.toNonAssocSemiring O (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                      (@Semiring.toNonAssocSemiring LL
                        (@DivisionSemiring.toSemiring LL
                          (@Semifield.toDivisionSemiring LL (@Field.toSemifield LL inst_20)))))
                    (@Algebra.algebraMap O LL (@CommRing.toCommSemiring O inst_23)
                      (@DivisionSemiring.toSemiring LL (@Semifield.toDivisionSemiring LL (@Field.toSemifield LL inst_20)))
                      inst_24)
                    o)
                  x) →
          @Formalism.MainNotions.DeltaInvariantLattices.P9W G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10
                    inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_22
                    inst_23 inst_24 v n W →
            @Formalism.MainNotions.LiftingTheory.coreH G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10
                      inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_22
                      inst_23 inst_24 v n W →
              @Formalism.MainNotions.LiftingTheory.lifta_Ring G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9
                        inst_10 inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21
                        inst_22 inst_23 inst_24 v n W →
                @Formalism.MainNotions.ArcLiftingSetup.SATPcore G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9
                          inst_10 inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 LL O inst_20 inst_21
                          inst_22 inst_23 inst_24 v n PD W →
                  @Formalism.MainNotions.LiftingTheory.CaseA G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9
                            inst_10 inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20
                            inst_21 inst_22 inst_23 inst_24 v n W →
                    (∀ (j r : Nat),
                        ∃ (u : @Formalism.BasicNotions.LetA O inst_23 n),
                          And
                            (@Membership.mem (@Formalism.BasicNotions.LetA O inst_23 n)
                              (@Subalgebra O (@Formalism.BasicNotions.LetA O inst_23 n) (@CommRing.toCommSemiring O inst_23)
                                (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                  @MvPowerSeries.instSemiring Unit O
                                    (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                (@Function.algebra O (ZMod n) (PowerSeries O) (@CommRing.toCommSemiring O inst_23)
                                  (@MvPowerSeries.instSemiring Unit O
                                    (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                  (@MvPowerSeries.instAlgebra Unit O O (@CommRing.toCommSemiring O inst_23)
                                    (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23))
                                    (@Algebra.id O (@CommRing.toCommSemiring O inst_23)))))
                              (@SetLike.instMembership
                                (@Subalgebra O (@Formalism.BasicNotions.LetA O inst_23 n) (@CommRing.toCommSemiring O inst_23)
                                  (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                    @MvPowerSeries.instSemiring Unit O
                                      (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                  (@Function.algebra O (ZMod n) (PowerSeries O) (@CommRing.toCommSemiring O inst_23)
                                    (@MvPowerSeries.instSemiring Unit O
                                      (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                    (@MvPowerSeries.instAlgebra Unit O O (@CommRing.toCommSemiring O inst_23)
                                      (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23))
                                      (@Algebra.id O (@CommRing.toCommSemiring O inst_23)))))
                                (@Formalism.BasicNotions.LetA O inst_23 n)
                                (@Subalgebra.instSetLike O (@Formalism.BasicNotions.LetA O inst_23 n) (@CommRing.toCommSemiring O inst_23)
                                  (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                    @MvPowerSeries.instSemiring Unit O
                                      (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                  (@Function.algebra O (ZMod n) (PowerSeries O) (@CommRing.toCommSemiring O inst_23)
                                    (@MvPowerSeries.instSemiring Unit O
                                      (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                    (@MvPowerSeries.instAlgebra Unit O O (@CommRing.toCommSemiring O inst_23)
                                      (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23))
                                      (@Algebra.id O (@CommRing.toCommSemiring O inst_23))))))
                              (@Formalism.BasicNotions.LocWach.AΔ G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B
                                BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19
                                PD LL O inst_20 inst_21 inst_23 inst_24 inst_22 v n W)
                              u)
                            (∃ (u' : @Formalism.BasicNotions.LetA O inst_23 n),
                              And
                                (@Membership.mem (@Formalism.BasicNotions.LetA O inst_23 n)
                                  (@Subalgebra O (@Formalism.BasicNotions.LetA O inst_23 n) (@CommRing.toCommSemiring O inst_23)
                                    (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                      @MvPowerSeries.instSemiring Unit O
                                        (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                    (@Function.algebra O (ZMod n) (PowerSeries O) (@CommRing.toCommSemiring O inst_23)
                                      (@MvPowerSeries.instSemiring Unit O
                                        (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                      (@MvPowerSeries.instAlgebra Unit O O (@CommRing.toCommSemiring O inst_23)
                                        (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23))
                                        (@Algebra.id O (@CommRing.toCommSemiring O inst_23)))))
                                  (@SetLike.instMembership
                                    (@Subalgebra O (@Formalism.BasicNotions.LetA O inst_23 n) (@CommRing.toCommSemiring O inst_23)
                                      (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                        @MvPowerSeries.instSemiring Unit O
                                          (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                      (@Function.algebra O (ZMod n) (PowerSeries O) (@CommRing.toCommSemiring O inst_23)
                                        (@MvPowerSeries.instSemiring Unit O
                                          (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                        (@MvPowerSeries.instAlgebra Unit O O (@CommRing.toCommSemiring O inst_23)
                                          (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23))
                                          (@Algebra.id O (@CommRing.toCommSemiring O inst_23)))))
                                    (@Formalism.BasicNotions.LetA O inst_23 n)
                                    (@Subalgebra.instSetLike O (@Formalism.BasicNotions.LetA O inst_23 n)
                                      (@CommRing.toCommSemiring O inst_23)
                                      (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                        @MvPowerSeries.instSemiring Unit O
                                          (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                      (@Function.algebra O (ZMod n) (PowerSeries O) (@CommRing.toCommSemiring O inst_23)
                                        (@MvPowerSeries.instSemiring Unit O
                                          (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                        (@MvPowerSeries.instAlgebra Unit O O (@CommRing.toCommSemiring O inst_23)
                                          (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23))
                                          (@Algebra.id O (@CommRing.toCommSemiring O inst_23))))))
                                  (@Formalism.BasicNotions.LocWach.AΔ G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7
                                    inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17
                                    inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24 inst_22 v n W)
                                  u')
                                (And
                                  (@Eq (@Formalism.BasicNotions.LetA O inst_23 n)
                                    (@HMul.hMul (@Formalism.BasicNotions.LetA O inst_23 n) (@Formalism.BasicNotions.LetA O inst_23 n)
                                      (@Formalism.BasicNotions.LetA O inst_23 n)
                                      (@instHMul (@Formalism.BasicNotions.LetA O inst_23 n)
                                        (@Pi.instMul (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                          @MvPowerSeries.instMul Unit O
                                            (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23))))
                                      u u')
                                    (@OfNat.ofNat (@Formalism.BasicNotions.LetA O inst_23 n) (nat_lit 1)
                                      (@One.toOfNat1 (@Formalism.BasicNotions.LetA O inst_23 n)
                                        (@Pi.instOne (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                          @MvPowerSeries.instOne Unit O
                                            (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23))))))
                                  (@Eq (@Formalism.BasicNotions.LetA O inst_23 n)
                                    (@HPow.hPow (@Formalism.BasicNotions.LetA O inst_23 n) Nat (@Formalism.BasicNotions.LetA O inst_23 n)
                                      (@instHPow (@Formalism.BasicNotions.LetA O inst_23 n) Nat
                                        (@Pi.instPow (ZMod n) Nat (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                          @NPow.toPow (PowerSeries O)
                                            (@Monoid.toNPow (PowerSeries O)
                                              (@Semiring.toMonoid (PowerSeries O)
                                                (@MvPowerSeries.instSemiring Unit O
                                                  (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))))))
                                      (@DFunLike.coe
                                        (@AlgHom O (@Formalism.BasicNotions.LetA O inst_23 n) (@Formalism.BasicNotions.LetA O inst_23 n)
                                          (@CommRing.toCommSemiring O inst_23)
                                          (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                            @MvPowerSeries.instSemiring Unit O
                                              (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                          (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                            @MvPowerSeries.instSemiring Unit O
                                              (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                          (@Function.algebra O (ZMod n) (PowerSeries O) (@CommRing.toCommSemiring O inst_23)
                                            (@MvPowerSeries.instSemiring Unit O
                                              (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                            (@MvPowerSeries.instAlgebra Unit O O (@CommRing.toCommSemiring O inst_23)
                                              (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23))
                                              (@Algebra.id O (@CommRing.toCommSemiring O inst_23))))
                                          (@Function.algebra O (ZMod n) (PowerSeries O) (@CommRing.toCommSemiring O inst_23)
                                            (@MvPowerSeries.instSemiring Unit O
                                              (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                            (@MvPowerSeries.instAlgebra Unit O O (@CommRing.toCommSemiring O inst_23)
                                              (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23))
                                              (@Algebra.id O (@CommRing.toCommSemiring O inst_23)))))
                                        (@Formalism.BasicNotions.LetA O inst_23 n)
                                        (fun (x : @Formalism.BasicNotions.LetA O inst_23 n) ↦ @Formalism.BasicNotions.LetA O inst_23 n)
                                        (@AlgHom.funLike O (@Formalism.BasicNotions.LetA O inst_23 n) (@Formalism.BasicNotions.LetA O inst_23 n)
                                          (@CommRing.toCommSemiring O inst_23)
                                          (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                            @MvPowerSeries.instSemiring Unit O
                                              (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                          (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                            @MvPowerSeries.instSemiring Unit O
                                              (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                          (@Function.algebra O (ZMod n) (PowerSeries O) (@CommRing.toCommSemiring O inst_23)
                                            (@MvPowerSeries.instSemiring Unit O
                                              (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                            (@MvPowerSeries.instAlgebra Unit O O (@CommRing.toCommSemiring O inst_23)
                                              (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23))
                                              (@Algebra.id O (@CommRing.toCommSemiring O inst_23))))
                                          (@Function.algebra O (ZMod n) (PowerSeries O) (@CommRing.toCommSemiring O inst_23)
                                            (@MvPowerSeries.instSemiring Unit O
                                              (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                            (@MvPowerSeries.instAlgebra Unit O O (@CommRing.toCommSemiring O inst_23)
                                              (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23))
                                              (@Algebra.id O (@CommRing.toCommSemiring O inst_23)))))
                                        (@HPow.hPow
                                          (@AlgHom O (@Formalism.BasicNotions.LetA O inst_23 n) (@Formalism.BasicNotions.LetA O inst_23 n)
                                            (@CommRing.toCommSemiring O inst_23)
                                            (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                              @MvPowerSeries.instSemiring Unit O
                                                (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                            (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                              @MvPowerSeries.instSemiring Unit O
                                                (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                            (@Function.algebra O (ZMod n) (PowerSeries O)
                                              (@CommRing.toCommSemiring O inst_23)
                                              (@MvPowerSeries.instSemiring Unit O
                                                (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                              (@MvPowerSeries.instAlgebra Unit O O (@CommRing.toCommSemiring O inst_23)
                                                (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23))
                                                (@Algebra.id O (@CommRing.toCommSemiring O inst_23))))
                                            (@Function.algebra O (ZMod n) (PowerSeries O)
                                              (@CommRing.toCommSemiring O inst_23)
                                              (@MvPowerSeries.instSemiring Unit O
                                                (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                              (@MvPowerSeries.instAlgebra Unit O O (@CommRing.toCommSemiring O inst_23)
                                                (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23))
                                                (@Algebra.id O (@CommRing.toCommSemiring O inst_23)))))
                                          Nat
                                          (@AlgHom O (@Formalism.BasicNotions.LetA O inst_23 n) (@Formalism.BasicNotions.LetA O inst_23 n)
                                            (@CommRing.toCommSemiring O inst_23)
                                            (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                              @MvPowerSeries.instSemiring Unit O
                                                (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                            (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                              @MvPowerSeries.instSemiring Unit O
                                                (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                            (@Function.algebra O (ZMod n) (PowerSeries O)
                                              (@CommRing.toCommSemiring O inst_23)
                                              (@MvPowerSeries.instSemiring Unit O
                                                (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                              (@MvPowerSeries.instAlgebra Unit O O (@CommRing.toCommSemiring O inst_23)
                                                (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23))
                                                (@Algebra.id O (@CommRing.toCommSemiring O inst_23))))
                                            (@Function.algebra O (ZMod n) (PowerSeries O)
                                              (@CommRing.toCommSemiring O inst_23)
                                              (@MvPowerSeries.instSemiring Unit O
                                                (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                              (@MvPowerSeries.instAlgebra Unit O O (@CommRing.toCommSemiring O inst_23)
                                                (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23))
                                                (@Algebra.id O (@CommRing.toCommSemiring O inst_23)))))
                                          (@instHPow
                                            (@AlgHom O (@Formalism.BasicNotions.LetA O inst_23 n) (@Formalism.BasicNotions.LetA O inst_23 n)
                                              (@CommRing.toCommSemiring O inst_23)
                                              (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                                @MvPowerSeries.instSemiring Unit O
                                                  (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                              (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                                @MvPowerSeries.instSemiring Unit O
                                                  (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                              (@Function.algebra O (ZMod n) (PowerSeries O)
                                                (@CommRing.toCommSemiring O inst_23)
                                                (@MvPowerSeries.instSemiring Unit O
                                                  (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                                (@MvPowerSeries.instAlgebra Unit O O (@CommRing.toCommSemiring O inst_23)
                                                  (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23))
                                                  (@Algebra.id O (@CommRing.toCommSemiring O inst_23))))
                                              (@Function.algebra O (ZMod n) (PowerSeries O)
                                                (@CommRing.toCommSemiring O inst_23)
                                                (@MvPowerSeries.instSemiring Unit O
                                                  (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                                (@MvPowerSeries.instAlgebra Unit O O (@CommRing.toCommSemiring O inst_23)
                                                  (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23))
                                                  (@Algebra.id O (@CommRing.toCommSemiring O inst_23)))))
                                            Nat
                                            (@NPow.toPow
                                              (@AlgHom O (@Formalism.BasicNotions.LetA O inst_23 n) (@Formalism.BasicNotions.LetA O inst_23 n)
                                                (@CommRing.toCommSemiring O inst_23)
                                                (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                                  @MvPowerSeries.instSemiring Unit O
                                                    (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                                (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                                  @MvPowerSeries.instSemiring Unit O
                                                    (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                                (@Function.algebra O (ZMod n) (PowerSeries O)
                                                  (@CommRing.toCommSemiring O inst_23)
                                                  (@MvPowerSeries.instSemiring Unit O
                                                    (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                                  (@MvPowerSeries.instAlgebra Unit O O (@CommRing.toCommSemiring O inst_23)
                                                    (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23))
                                                    (@Algebra.id O (@CommRing.toCommSemiring O inst_23))))
                                                (@Function.algebra O (ZMod n) (PowerSeries O)
                                                  (@CommRing.toCommSemiring O inst_23)
                                                  (@MvPowerSeries.instSemiring Unit O
                                                    (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                                  (@MvPowerSeries.instAlgebra Unit O O (@CommRing.toCommSemiring O inst_23)
                                                    (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23))
                                                    (@Algebra.id O (@CommRing.toCommSemiring O inst_23)))))
                                              (@Monoid.toNPow
                                                (@AlgHom O (@Formalism.BasicNotions.LetA O inst_23 n) (@Formalism.BasicNotions.LetA O inst_23 n)
                                                  (@CommRing.toCommSemiring O inst_23)
                                                  (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O)
                                                    fun (i : ZMod n) ↦
                                                    @MvPowerSeries.instSemiring Unit O
                                                      (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                                  (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O)
                                                    fun (i : ZMod n) ↦
                                                    @MvPowerSeries.instSemiring Unit O
                                                      (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                                  (@Function.algebra O (ZMod n) (PowerSeries O)
                                                    (@CommRing.toCommSemiring O inst_23)
                                                    (@MvPowerSeries.instSemiring Unit O
                                                      (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                                    (@MvPowerSeries.instAlgebra Unit O O
                                                      (@CommRing.toCommSemiring O inst_23)
                                                      (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23))
                                                      (@Algebra.id O (@CommRing.toCommSemiring O inst_23))))
                                                  (@Function.algebra O (ZMod n) (PowerSeries O)
                                                    (@CommRing.toCommSemiring O inst_23)
                                                    (@MvPowerSeries.instSemiring Unit O
                                                      (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                                    (@MvPowerSeries.instAlgebra Unit O O
                                                      (@CommRing.toCommSemiring O inst_23)
                                                      (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23))
                                                      (@Algebra.id O (@CommRing.toCommSemiring O inst_23)))))
                                                (@AlgHom.End O (@Formalism.BasicNotions.LetA O inst_23 n)
                                                  (@CommRing.toCommSemiring O inst_23)
                                                  (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O)
                                                    fun (i : ZMod n) ↦
                                                    @MvPowerSeries.instSemiring Unit O
                                                      (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                                  (@Function.algebra O (ZMod n) (PowerSeries O)
                                                    (@CommRing.toCommSemiring O inst_23)
                                                    (@MvPowerSeries.instSemiring Unit O
                                                      (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                                    (@MvPowerSeries.instAlgebra Unit O O
                                                      (@CommRing.toCommSemiring O inst_23)
                                                      (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23))
                                                      (@Algebra.id O (@CommRing.toCommSemiring O inst_23))))))))
                                          (@Formalism.BasicNotions.LocWach.φA G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6
                                            inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15
                                            inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24 inst_22
                                            v n W)
                                          j)
                                        (@Formalism.BasicNotions.LocWach.π₀ G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6
                                          inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15 inst_16
                                          inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24 inst_22 v n W))
                                      r)
                                    (@HMul.hMul (@Formalism.BasicNotions.LetA O inst_23 n) (@Formalism.BasicNotions.LetA O inst_23 n)
                                      (@Formalism.BasicNotions.LetA O inst_23 n)
                                      (@instHMul (@Formalism.BasicNotions.LetA O inst_23 n)
                                        (@Pi.instMul (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                          @MvPowerSeries.instMul Unit O
                                            (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23))))
                                      (@HMul.hMul (@Formalism.BasicNotions.LetA O inst_23 n) (@Formalism.BasicNotions.LetA O inst_23 n)
                                        (@Formalism.BasicNotions.LetA O inst_23 n)
                                        (@instHMul (@Formalism.BasicNotions.LetA O inst_23 n)
                                          (@Pi.instMul (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                            @MvPowerSeries.instMul Unit O
                                              (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23))))
                                        u
                                        (@HPow.hPow (@Formalism.BasicNotions.LetA O inst_23 n) Nat (@Formalism.BasicNotions.LetA O inst_23 n)
                                          (@instHPow (@Formalism.BasicNotions.LetA O inst_23 n) Nat
                                            (@Pi.instPow (ZMod n) Nat (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                              @NPow.toPow (PowerSeries O)
                                                (@Monoid.toNPow (PowerSeries O)
                                                  (@Semiring.toMonoid (PowerSeries O)
                                                    (@MvPowerSeries.instSemiring Unit O
                                                      (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))))))
                                          (@Formalism.BasicNotions.LocWach.π₀ G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6
                                            inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15
                                            inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24 inst_22
                                            v n W)
                                          r))
                                      (∏ k ∈ Finset.range j,
                                        @HPow.hPow (@Formalism.BasicNotions.LetA O inst_23 n) Nat (@Formalism.BasicNotions.LetA O inst_23 n)
                                          (@instHPow (@Formalism.BasicNotions.LetA O inst_23 n) Nat
                                            (@Pi.instPow (ZMod n) Nat (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                              @NPow.toPow (PowerSeries O)
                                                (@Monoid.toNPow (PowerSeries O)
                                                  (@Semiring.toMonoid (PowerSeries O)
                                                    (@MvPowerSeries.instSemiring Unit O
                                                      (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))))))
                                          (@Formalism.MainNotions.LiftingTheory.pk G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7
                                            inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15 inst_16
                                            inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_22 inst_23 inst_24 v n W k)
                                          (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                                            (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat)
                                              (@Formalism.WeaklyAdmissibleFiltrations.PeriodData.p G inst Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6
                                                inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15
                                                inst_16 inst_17 inst_18 inst_19 PD)
                                              (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                                            r))))))) →
                      ∀ (T : @Formalism.BasicNotions.LocLat G inst inst_1 Qp LL O inst_2 inst_20 inst_21 inst_23 inst_24 inst_22),
                        @Formalism.WeaklyAdmissibleFiltrations.IsCrys G inst Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10
                                  inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL inst_20 inst_21
                                  (@Formalism.BasicNotions.LocLat.V G inst inst_1 Qp LL O inst_2 inst_20 inst_21 inst_23 inst_24 inst_22 T)
                                  (@Formalism.BasicNotions.LocLat.acg G inst inst_1 Qp LL O inst_2 inst_20 inst_21 inst_23 inst_24 inst_22 T)
                                  (@Formalism.BasicNotions.LocLat.modLL G inst inst_1 Qp LL O inst_2 inst_20 inst_21 inst_23 inst_24 inst_22 T)
                                  (@Formalism.BasicNotions.LocLat.modQp G inst inst_1 Qp LL O inst_2 inst_20 inst_21 inst_23 inst_24 inst_22 T)
                                  (@Formalism.BasicNotions.LocLat.towQp G inst inst_1 Qp LL O inst_2 inst_20 inst_21 inst_23 inst_24 inst_22 T)
                                  (@Formalism.BasicNotions.LocLat.ρ G inst inst_1 Qp LL O inst_2 inst_20 inst_21 inst_23 inst_24 inst_22 T) →
                          ∀ (i : ZMod n) {j M X σ : Nat},
                            @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) j →
                              ∀ (r s : Nat → @Formalism.BasicNotions.LetA O inst_23 n),
                                (∀ (y : Nat),
                                    And
                                      (@Formalism.MainNotions.CrystallineLiftingInputs.IsRem G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7
                                        inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17
                                        inst_18 inst_19 PD LL O inst_20 inst_21 inst_22 inst_23 inst_24 v n W j M X y (r y))
                                      (@Eq (@Formalism.BasicNotions.LetA O inst_23 n)
                                        (@HMul.hMul (@Formalism.BasicNotions.LetA O inst_23 n) (@Formalism.BasicNotions.LetA O inst_23 n)
                                          (@Formalism.BasicNotions.LetA O inst_23 n)
                                          (@instHMul (@Formalism.BasicNotions.LetA O inst_23 n)
                                            (@Pi.instMul (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                              @MvPowerSeries.instMul Unit O
                                                (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23))))
                                          (@HPow.hPow (@Formalism.BasicNotions.LetA O inst_23 n) Nat (@Formalism.BasicNotions.LetA O inst_23 n)
                                            (@instHPow (@Formalism.BasicNotions.LetA O inst_23 n) Nat
                                              (@Pi.instPow (ZMod n) Nat (fun (a : ZMod n) ↦ PowerSeries O)
                                                fun (i : ZMod n) ↦
                                                @NPow.toPow (PowerSeries O)
                                                  (@Monoid.toNPow (PowerSeries O)
                                                    (@Semiring.toMonoid (PowerSeries O)
                                                      (@MvPowerSeries.instSemiring Unit O
                                                        (@CommSemiring.toSemiring O
                                                          (@CommRing.toCommSemiring O inst_23)))))))
                                            (@Nat.cast (@Formalism.BasicNotions.LetA O inst_23 n)
                                              (@Pi.instNatCast (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O)
                                                fun (a : ZMod n) ↦
                                                @AddMonoidWithOne.toNatCast (PowerSeries O)
                                                  (@MvPowerSeries.instAddMonoidWithOne Unit O
                                                    (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23))))
                                              (@Formalism.WeaklyAdmissibleFiltrations.PeriodData.p G inst Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6
                                                inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15
                                                inst_16 inst_17 inst_18 inst_19 PD))
                                            (Formalism.MainNotions.CrystallineLiftingInputs.eY
                                              (@Formalism.WeaklyAdmissibleFiltrations.PeriodData.p G inst Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6
                                                inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15
                                                inst_16 inst_17 inst_18 inst_19 PD)
                                              y))
                                          (s y))
                                        (@HMul.hMul (@Formalism.BasicNotions.LetA O inst_23 n) (@Formalism.BasicNotions.LetA O inst_23 n)
                                          (@Formalism.BasicNotions.LetA O inst_23 n)
                                          (@instHMul (@Formalism.BasicNotions.LetA O inst_23 n)
                                            (@Pi.instMul (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                              @MvPowerSeries.instMul Unit O
                                                (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23))))
                                          (@HPow.hPow (@Formalism.BasicNotions.LetA O inst_23 n) Nat (@Formalism.BasicNotions.LetA O inst_23 n)
                                            (@instHPow (@Formalism.BasicNotions.LetA O inst_23 n) Nat
                                              (@Pi.instPow (ZMod n) Nat (fun (a : ZMod n) ↦ PowerSeries O)
                                                fun (i : ZMod n) ↦
                                                @NPow.toPow (PowerSeries O)
                                                  (@Monoid.toNPow (PowerSeries O)
                                                    (@Semiring.toMonoid (PowerSeries O)
                                                      (@MvPowerSeries.instSemiring Unit O
                                                        (@CommSemiring.toSemiring O
                                                          (@CommRing.toCommSemiring O inst_23)))))))
                                            (@Nat.cast (@Formalism.BasicNotions.LetA O inst_23 n)
                                              (@Pi.instNatCast (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O)
                                                fun (a : ZMod n) ↦
                                                @AddMonoidWithOne.toNatCast (PowerSeries O)
                                                  (@MvPowerSeries.instAddMonoidWithOne Unit O
                                                    (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23))))
                                              (@Formalism.WeaklyAdmissibleFiltrations.PeriodData.p G inst Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6
                                                inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15
                                                inst_16 inst_17 inst_18 inst_19 PD))
                                            σ)
                                          (r y)))) →
                                  ∀
                                    (p :
                                      @Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7
                                        inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17
                                        inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24 inst_22 v n W T),
                                    @Membership.mem
                                        (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6
                                          inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15 inst_16
                                          inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24 inst_22 v n W T)
                                        (@Submodule (@Formalism.BasicNotions.LetA O inst_23 n)
                                          (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6
                                            inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15
                                            inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24 inst_22
                                            v n W T)
                                          (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                            @MvPowerSeries.instSemiring Unit O
                                              (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                          (@AddCommGroup.toAddCommMonoid
                                            (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6
                                              inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15
                                              inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
                                              inst_22 v n W T)
                                            (@Formalism.BasicNotions.LocWach.ddAcg G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                              inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14
                                              inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23
                                              inst_24 inst_22 v n W T))
                                          (@Formalism.BasicNotions.LocWach.ddModA G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6
                                            inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15
                                            inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24 inst_22
                                            v n W T))
                                        (@SetLike.instMembership
                                          (@Submodule (@Formalism.BasicNotions.LetA O inst_23 n)
                                            (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6
                                              inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15
                                              inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
                                              inst_22 v n W T)
                                            (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                              @MvPowerSeries.instSemiring Unit O
                                                (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                            (@AddCommGroup.toAddCommMonoid
                                              (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6
                                                inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15
                                                inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
                                                inst_22 v n W T)
                                              (@Formalism.BasicNotions.LocWach.ddAcg G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14
                                                inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23
                                                inst_24 inst_22 v n W T))
                                            (@Formalism.BasicNotions.LocWach.ddModA G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                              inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14
                                              inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23
                                              inst_24 inst_22 v n W T))
                                          (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6
                                            inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15
                                            inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24 inst_22
                                            v n W T)
                                          (@Submodule.setLike (@Formalism.BasicNotions.LetA O inst_23 n)
                                            (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6
                                              inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15
                                              inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
                                              inst_22 v n W T)
                                            (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                              @MvPowerSeries.instSemiring Unit O
                                                (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                            (@AddCommGroup.toAddCommMonoid
                                              (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6
                                                inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15
                                                inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
                                                inst_22 v n W T)
                                              (@Formalism.BasicNotions.LocWach.ddAcg G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14
                                                inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23
                                                inst_24 inst_22 v n W T))
                                            (@Formalism.BasicNotions.LocWach.ddModA G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                              inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14
                                              inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23
                                              inst_24 inst_22 v n W T)))
                                        (@Formalism.MainNotions.CrystallineLiftingInputs.pullJ G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7
                                          inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15 inst_16
                                          inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_22 inst_23 inst_24 v n W T i
                                          j)
                                        p →
                                      ∃ (p' :
                                        @Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7
                                          inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15 inst_16
                                          inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24 inst_22 v n W T),
                                        And
                                          (@Membership.mem
                                            (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6
                                              inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15
                                              inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
                                              inst_22 v n W T)
                                            (@Submodule (@Formalism.BasicNotions.LetA O inst_23 n)
                                              (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6
                                                inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15
                                                inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
                                                inst_22 v n W T)
                                              (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                                @MvPowerSeries.instSemiring Unit O
                                                  (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                              (@AddCommGroup.toAddCommMonoid
                                                (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                  inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14
                                                  inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23
                                                  inst_24 inst_22 v n W T)
                                                (@Formalism.BasicNotions.LocWach.ddAcg G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                  inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14
                                                  inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23
                                                  inst_24 inst_22 v n W T))
                                              (@Formalism.BasicNotions.LocWach.ddModA G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14
                                                inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23
                                                inst_24 inst_22 v n W T))
                                            (@SetLike.instMembership
                                              (@Submodule (@Formalism.BasicNotions.LetA O inst_23 n)
                                                (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                  inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14
                                                  inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23
                                                  inst_24 inst_22 v n W T)
                                                (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                                  @MvPowerSeries.instSemiring Unit O
                                                    (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                                (@AddCommGroup.toAddCommMonoid
                                                  (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                    inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13
                                                    inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21
                                                    inst_23 inst_24 inst_22 v n W T)
                                                  (@Formalism.BasicNotions.LocWach.ddAcg G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                    inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13
                                                    inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21
                                                    inst_23 inst_24 inst_22 v n W T))
                                                (@Formalism.BasicNotions.LocWach.ddModA G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                  inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14
                                                  inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23
                                                  inst_24 inst_22 v n W T))
                                              (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6
                                                inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15
                                                inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
                                                inst_22 v n W T)
                                              (@Submodule.setLike (@Formalism.BasicNotions.LetA O inst_23 n)
                                                (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                  inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14
                                                  inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23
                                                  inst_24 inst_22 v n W T)
                                                (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                                  @MvPowerSeries.instSemiring Unit O
                                                    (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                                (@AddCommGroup.toAddCommMonoid
                                                  (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                    inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13
                                                    inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21
                                                    inst_23 inst_24 inst_22 v n W T)
                                                  (@Formalism.BasicNotions.LocWach.ddAcg G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                    inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13
                                                    inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21
                                                    inst_23 inst_24 inst_22 v n W T))
                                                (@Formalism.BasicNotions.LocWach.ddModA G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                  inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14
                                                  inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23
                                                  inst_24 inst_22 v n W T)))
                                            (@Formalism.MainNotions.CrystallineLiftingInputs.pullJ G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6
                                              inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15
                                              inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_22 inst_23
                                              inst_24 v n W T i j)
                                            p')
                                          (@Membership.mem
                                            (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6
                                              inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15
                                              inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
                                              inst_22 v n W T)
                                            (@Submodule (@Formalism.BasicNotions.LetA O inst_23 n)
                                              (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6
                                                inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15
                                                inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
                                                inst_22 v n W T)
                                              (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                                @MvPowerSeries.instSemiring Unit O
                                                  (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                              (@AddCommGroup.toAddCommMonoid
                                                (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                  inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14
                                                  inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23
                                                  inst_24 inst_22 v n W T)
                                                (@Formalism.BasicNotions.LocWach.ddAcg G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                  inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14
                                                  inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23
                                                  inst_24 inst_22 v n W T))
                                              (@Formalism.BasicNotions.LocWach.ddModA G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14
                                                inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23
                                                inst_24 inst_22 v n W T))
                                            (@SetLike.instMembership
                                              (@Submodule (@Formalism.BasicNotions.LetA O inst_23 n)
                                                (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                  inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14
                                                  inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23
                                                  inst_24 inst_22 v n W T)
                                                (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                                  @MvPowerSeries.instSemiring Unit O
                                                    (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                                (@AddCommGroup.toAddCommMonoid
                                                  (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                    inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13
                                                    inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21
                                                    inst_23 inst_24 inst_22 v n W T)
                                                  (@Formalism.BasicNotions.LocWach.ddAcg G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                    inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13
                                                    inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21
                                                    inst_23 inst_24 inst_22 v n W T))
                                                (@Formalism.BasicNotions.LocWach.ddModA G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                  inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14
                                                  inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23
                                                  inst_24 inst_22 v n W T))
                                              (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6
                                                inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15
                                                inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
                                                inst_22 v n W T)
                                              (@Submodule.setLike (@Formalism.BasicNotions.LetA O inst_23 n)
                                                (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                  inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14
                                                  inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23
                                                  inst_24 inst_22 v n W T)
                                                (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                                                  @MvPowerSeries.instSemiring Unit O
                                                    (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                                (@AddCommGroup.toAddCommMonoid
                                                  (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                    inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13
                                                    inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21
                                                    inst_23 inst_24 inst_22 v n W T)
                                                  (@Formalism.BasicNotions.LocWach.ddAcg G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                    inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13
                                                    inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21
                                                    inst_23 inst_24 inst_22 v n W T))
                                                (@Formalism.BasicNotions.LocWach.ddModA G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                  inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14
                                                  inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23
                                                  inst_24 inst_22 v n W T)))
                                            (@UpperTheory.Reformulated.B.IntegerSpanGenerators.Zspan G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                              inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14
                                              inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_22
                                              inst_23 inst_24 v n W T i j M X σ)
                                            (@HSub.hSub
                                              (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6
                                                inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15
                                                inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
                                                inst_22 v n W T)
                                              (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6
                                                inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15
                                                inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
                                                inst_22 v n W T)
                                              (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6
                                                inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15
                                                inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
                                                inst_22 v n W T)
                                              (@instHSub
                                                (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                  inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14
                                                  inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23
                                                  inst_24 inst_22 v n W T)
                                                (@SubNegMonoid.toSub
                                                  (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                    inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13
                                                    inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21
                                                    inst_23 inst_24 inst_22 v n W T)
                                                  (@AddGroup.toSubNegMonoid
                                                    (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                      inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13
                                                      inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20
                                                      inst_21 inst_23 inst_24 inst_22 v n W T)
                                                    (@AddCommGroup.toAddGroup
                                                      (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4
                                                        inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12
                                                        inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O
                                                        inst_20 inst_21 inst_23 inst_24 inst_22 v n W T)
                                                      (@Formalism.BasicNotions.LocWach.ddAcg G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4
                                                        inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12
                                                        inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O
                                                        inst_20 inst_21 inst_23 inst_24 inst_22 v n W T)))))
                                              (@HSMul.hSMul O
                                                (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                  inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14
                                                  inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23
                                                  inst_24 inst_22 v n W T)
                                                (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                  inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14
                                                  inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23
                                                  inst_24 inst_22 v n W T)
                                                (@instHSMul O
                                                  (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                    inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13
                                                    inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21
                                                    inst_23 inst_24 inst_22 v n W T)
                                                  (@SMulZeroClass.toSMul O
                                                    (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                      inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13
                                                      inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20
                                                      inst_21 inst_23 inst_24 inst_22 v n W T)
                                                    (@AddZero.toZero
                                                      (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4
                                                        inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12
                                                        inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O
                                                        inst_20 inst_21 inst_23 inst_24 inst_22 v n W T)
                                                      (@AddZeroClass.toAddZero
                                                        (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4
                                                          inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12
                                                          inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O
                                                          inst_20 inst_21 inst_23 inst_24 inst_22 v n W T)
                                                        (@AddMonoid.toAddZeroClass
                                                          (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4
                                                            inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12
                                                            inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O
                                                            inst_20 inst_21 inst_23 inst_24 inst_22 v n W T)
                                                          (@SubNegMonoid.toAddMonoid
                                                            (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4
                                                              inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11
                                                              inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18
                                                              inst_19 PD LL O inst_20 inst_21 inst_23 inst_24 inst_22 v n W
                                                              T)
                                                            (@AddGroup.toSubNegMonoid
                                                              (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3
                                                                inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10
                                                                inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17
                                                                inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
                                                                inst_22 v n W T)
                                                              (@AddCommGroup.toAddGroup
                                                                (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3
                                                                  inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10
                                                                  inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17
                                                                  inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
                                                                  inst_22 v n W T)
                                                                (@Formalism.BasicNotions.LocWach.ddAcg G inst inst_1 Qp K₀ K inst_2 inst_3
                                                                  inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10
                                                                  inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17
                                                                  inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
                                                                  inst_22 v n W T)))))))
                                                    (@DistribSMul.toSMulZeroClass O
                                                      (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4
                                                        inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12
                                                        inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O
                                                        inst_20 inst_21 inst_23 inst_24 inst_22 v n W T)
                                                      (@AddMonoid.toAddZeroClass
                                                        (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4
                                                          inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12
                                                          inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O
                                                          inst_20 inst_21 inst_23 inst_24 inst_22 v n W T)
                                                        (@SubNegMonoid.toAddMonoid
                                                          (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4
                                                            inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12
                                                            inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O
                                                            inst_20 inst_21 inst_23 inst_24 inst_22 v n W T)
                                                          (@AddGroup.toSubNegMonoid
                                                            (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4
                                                              inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11
                                                              inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18
                                                              inst_19 PD LL O inst_20 inst_21 inst_23 inst_24 inst_22 v n W
                                                              T)
                                                            (@AddCommGroup.toAddGroup
                                                              (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3
                                                                inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10
                                                                inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17
                                                                inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
                                                                inst_22 v n W T)
                                                              (@Formalism.BasicNotions.LocWach.ddAcg G inst inst_1 Qp K₀ K inst_2 inst_3
                                                                inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10
                                                                inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17
                                                                inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
                                                                inst_22 v n W T)))))
                                                      (@DistribMulAction.toDistribSMul O
                                                        (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4
                                                          inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12
                                                          inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O
                                                          inst_20 inst_21 inst_23 inst_24 inst_22 v n W T)
                                                        (@Semiring.toMonoid O
                                                          (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                                                        (@SubNegMonoid.toAddMonoid
                                                          (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4
                                                            inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12
                                                            inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O
                                                            inst_20 inst_21 inst_23 inst_24 inst_22 v n W T)
                                                          (@AddGroup.toSubNegMonoid
                                                            (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4
                                                              inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11
                                                              inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18
                                                              inst_19 PD LL O inst_20 inst_21 inst_23 inst_24 inst_22 v n W
                                                              T)
                                                            (@AddCommGroup.toAddGroup
                                                              (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3
                                                                inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10
                                                                inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17
                                                                inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
                                                                inst_22 v n W T)
                                                              (@Formalism.BasicNotions.LocWach.ddAcg G inst inst_1 Qp K₀ K inst_2 inst_3
                                                                inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10
                                                                inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17
                                                                inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
                                                                inst_22 v n W T))))
                                                        (@Module.toDistribMulAction O
                                                          (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4
                                                            inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12
                                                            inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O
                                                            inst_20 inst_21 inst_23 inst_24 inst_22 v n W T)
                                                          (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23))
                                                          (@AddCommGroup.toAddCommMonoid
                                                            (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4
                                                              inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11
                                                              inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18
                                                              inst_19 PD LL O inst_20 inst_21 inst_23 inst_24 inst_22 v n W
                                                              T)
                                                            (@Formalism.BasicNotions.LocWach.ddAcg G inst inst_1 Qp K₀ K inst_2 inst_3
                                                              inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10
                                                              inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17
                                                              inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
                                                              inst_22 v n W T))
                                                          (@Formalism.BasicNotions.LocWach.ddModO G inst inst_1 Qp K₀ K inst_2 inst_3
                                                            inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11
                                                            inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19
                                                            PD LL O inst_20 inst_21 inst_23 inst_24 inst_22 v n W T))))))
                                                (@HPow.hPow O Nat O
                                                  (@instHPow O Nat
                                                    (@NPow.toPow O
                                                      (@Monoid.toNPow O
                                                        (@Semiring.toMonoid O
                                                          (@CommSemiring.toSemiring O
                                                            (@CommRing.toCommSemiring O inst_23))))))
                                                  (@Nat.cast O
                                                    (@AddMonoidWithOne.toNatCast O
                                                      (@AddGroupWithOne.toAddMonoidWithOne O
                                                        (@Ring.toAddGroupWithOne O (@CommRing.toRing O inst_23))))
                                                    (@Formalism.WeaklyAdmissibleFiltrations.PeriodData.p G inst Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6
                                                      inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14
                                                      inst_15 inst_16 inst_17 inst_18 inst_19 PD))
                                                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                                                    (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) σ))
                                                p)
                                              (@HSMul.hSMul (@Formalism.BasicNotions.LetA O inst_23 n)
                                                (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                  inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14
                                                  inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23
                                                  inst_24 inst_22 v n W T)
                                                (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                  inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14
                                                  inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23
                                                  inst_24 inst_22 v n W T)
                                                (@instHSMul (@Formalism.BasicNotions.LetA O inst_23 n)
                                                  (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                    inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13
                                                    inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21
                                                    inst_23 inst_24 inst_22 v n W T)
                                                  (@SMulZeroClass.toSMul (@Formalism.BasicNotions.LetA O inst_23 n)
                                                    (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                      inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13
                                                      inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20
                                                      inst_21 inst_23 inst_24 inst_22 v n W T)
                                                    (@AddZero.toZero
                                                      (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4
                                                        inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12
                                                        inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O
                                                        inst_20 inst_21 inst_23 inst_24 inst_22 v n W T)
                                                      (@AddZeroClass.toAddZero
                                                        (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4
                                                          inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12
                                                          inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O
                                                          inst_20 inst_21 inst_23 inst_24 inst_22 v n W T)
                                                        (@AddMonoid.toAddZeroClass
                                                          (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4
                                                            inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12
                                                            inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O
                                                            inst_20 inst_21 inst_23 inst_24 inst_22 v n W T)
                                                          (@SubNegMonoid.toAddMonoid
                                                            (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4
                                                              inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11
                                                              inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18
                                                              inst_19 PD LL O inst_20 inst_21 inst_23 inst_24 inst_22 v n W
                                                              T)
                                                            (@AddGroup.toSubNegMonoid
                                                              (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3
                                                                inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10
                                                                inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17
                                                                inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
                                                                inst_22 v n W T)
                                                              (@AddCommGroup.toAddGroup
                                                                (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3
                                                                  inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10
                                                                  inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17
                                                                  inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
                                                                  inst_22 v n W T)
                                                                (@Formalism.BasicNotions.LocWach.ddAcg G inst inst_1 Qp K₀ K inst_2 inst_3
                                                                  inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10
                                                                  inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17
                                                                  inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
                                                                  inst_22 v n W T)))))))
                                                    (@DistribSMul.toSMulZeroClass (@Formalism.BasicNotions.LetA O inst_23 n)
                                                      (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4
                                                        inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12
                                                        inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O
                                                        inst_20 inst_21 inst_23 inst_24 inst_22 v n W T)
                                                      (@AddMonoid.toAddZeroClass
                                                        (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4
                                                          inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12
                                                          inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O
                                                          inst_20 inst_21 inst_23 inst_24 inst_22 v n W T)
                                                        (@SubNegMonoid.toAddMonoid
                                                          (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4
                                                            inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12
                                                            inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O
                                                            inst_20 inst_21 inst_23 inst_24 inst_22 v n W T)
                                                          (@AddGroup.toSubNegMonoid
                                                            (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4
                                                              inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11
                                                              inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18
                                                              inst_19 PD LL O inst_20 inst_21 inst_23 inst_24 inst_22 v n W
                                                              T)
                                                            (@AddCommGroup.toAddGroup
                                                              (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3
                                                                inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10
                                                                inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17
                                                                inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
                                                                inst_22 v n W T)
                                                              (@Formalism.BasicNotions.LocWach.ddAcg G inst inst_1 Qp K₀ K inst_2 inst_3
                                                                inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10
                                                                inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17
                                                                inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
                                                                inst_22 v n W T)))))
                                                      (@DistribMulAction.toDistribSMul (@Formalism.BasicNotions.LetA O inst_23 n)
                                                        (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4
                                                          inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12
                                                          inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O
                                                          inst_20 inst_21 inst_23 inst_24 inst_22 v n W T)
                                                        (@Pi.monoid (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O)
                                                          fun (i : ZMod n) ↦
                                                          @Semiring.toMonoid (PowerSeries O)
                                                            (@MvPowerSeries.instSemiring Unit O
                                                              (@CommSemiring.toSemiring O
                                                                (@CommRing.toCommSemiring O inst_23))))
                                                        (@SubNegMonoid.toAddMonoid
                                                          (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4
                                                            inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12
                                                            inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O
                                                            inst_20 inst_21 inst_23 inst_24 inst_22 v n W T)
                                                          (@AddGroup.toSubNegMonoid
                                                            (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4
                                                              inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11
                                                              inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18
                                                              inst_19 PD LL O inst_20 inst_21 inst_23 inst_24 inst_22 v n W
                                                              T)
                                                            (@AddCommGroup.toAddGroup
                                                              (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3
                                                                inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10
                                                                inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17
                                                                inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
                                                                inst_22 v n W T)
                                                              (@Formalism.BasicNotions.LocWach.ddAcg G inst inst_1 Qp K₀ K inst_2 inst_3
                                                                inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10
                                                                inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17
                                                                inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
                                                                inst_22 v n W T))))
                                                        (@Module.toDistribMulAction (@Formalism.BasicNotions.LetA O inst_23 n)
                                                          (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4
                                                            inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12
                                                            inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O
                                                            inst_20 inst_21 inst_23 inst_24 inst_22 v n W T)
                                                          (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O)
                                                            fun (i : ZMod n) ↦
                                                            @MvPowerSeries.instSemiring Unit O
                                                              (@CommSemiring.toSemiring O
                                                                (@CommRing.toCommSemiring O inst_23)))
                                                          (@AddCommGroup.toAddCommMonoid
                                                            (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4
                                                              inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11
                                                              inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18
                                                              inst_19 PD LL O inst_20 inst_21 inst_23 inst_24 inst_22 v n W
                                                              T)
                                                            (@Formalism.BasicNotions.LocWach.ddAcg G inst inst_1 Qp K₀ K inst_2 inst_3
                                                              inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10
                                                              inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17
                                                              inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
                                                              inst_22 v n W T))
                                                          (@Formalism.BasicNotions.LocWach.ddModA G inst inst_1 Qp K₀ K inst_2 inst_3
                                                            inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11
                                                            inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19
                                                            PD LL O inst_20 inst_21 inst_23 inst_24 inst_22 v n W T))))))
                                                (@Formalism.MainNotions.CrystallineLiftingInputs.fMX G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6
                                                  inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15
                                                  inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_22 inst_23
                                                  inst_24 v n W M X)
                                                p'))) := by sorry
