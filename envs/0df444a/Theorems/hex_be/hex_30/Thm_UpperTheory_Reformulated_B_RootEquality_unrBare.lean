-- Prove2me | Theorems.hex_be.hex_30.Thm_UpperTheory_Reformulated_B_RootEquality_unrBare
-- name    : UpperTheory.Reformulated.B.RootEquality.unrBare
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T21:31:21.446183+00:00
-- url     : https://prove2.me/theorems/be30a0da-fa4e-592e-a55a-489721791420
-- title:
--   Root Equality: unr Bare
-- statement:
--   The Root Equality construction uses the unr Bare property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/RootEquality.lean#L2093-L2343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/RootEquality.lean#L2093-L2343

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

theorem UpperTheory.Reformulated.B.RootEquality.unrBare :
    ∀ (l : Nat) [Fact (Nat.Prime l)] (F Ω : Type) [inst : Field F] [inst_1 : @NumberField F inst] [inst_2 : Field Ω]
      [inst_3 :
        @Algebra F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
          (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))]
      [@IsAlgClosure F Ω (@Field.toCommRing F inst) inst_2 inst_3

          (@Module.Flat.isTorsionFree F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
            (@Semiring.toAddCommMonoid Ω
              (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2))))
            (@Algebra.toModule F Ω (@CommRing.toCommSemiring F (@Field.toCommRing F inst))
              (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2))) inst_3)
            (@Module.Flat.instOfIsDedekindDomainOfIsTorsionFree F Ω (@Field.toCommRing F inst)
              (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)))
              (@Algebra.toModule F Ω (@CommRing.toCommSemiring F (@Field.toCommRing F inst))
                (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2))) inst_3)
              (@IsPrincipalIdealRing.isDedekindDomain F (@Field.toCommRing F inst)
                (@IsDomain.of_isSimpleRing F (@Field.toCommRing F inst)
                  (@DivisionRing.isSimpleRing F (@Field.toDivisionRing F inst)))
                (@IsPrincipalIdealRing.of_isSimpleRing F (@Field.toCommRing F inst)
                  (@DivisionRing.isSimpleRing F (@Field.toDivisionRing F inst))))
              (@Module.Flat.isTorsionFree F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                (@AddCommGroup.toAddCommMonoid Ω
                  (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2))))
                (@Algebra.toModule F Ω (@CommRing.toCommSemiring F (@Field.toCommRing F inst))
                  (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2))) inst_3)
                (@Module.FaithfullyFlat.toFlat F Ω (@Field.toCommRing F inst)
                  (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)))
                  (@Algebra.toModule F Ω (@CommRing.toCommSemiring F (@Field.toCommRing F inst))
                    (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2))) inst_3)
                  (@Module.FaithfullyFlat.instOfNontrivialOfFree F Ω (@Field.toCommRing F inst)
                    (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)))
                    (@Algebra.toModule F Ω (@CommRing.toCommSemiring F (@Field.toCommRing F inst))
                      (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))
                      inst_3)
                    (@IsLocalRing.toNontrivial Ω
                      (@CommSemiring.toSemiring Ω (@CommRing.toCommSemiring Ω (@Field.toCommRing Ω inst_2)))
                      (@UpperTheory.V.Alg.IsCO.toIsLocalRing Ω Ω (@Field.toCommRing Ω inst_2)
                        (@HenselianLocalRing.toIsLocalRing Ω (@Field.toCommRing Ω inst_2) (@Field.henselian Ω inst_2))
                        (@Field.toCommRing Ω inst_2)
                        (@Algebra.id Ω (@CommRing.toCommSemiring Ω (@Field.toCommRing Ω inst_2)))
                        (@UpperTheory.V.Alg.IsCO.self Ω (@Field.toCommRing Ω inst_2)
                          (@HenselianLocalRing.toIsLocalRing Ω (@Field.toCommRing Ω inst_2) (@Field.henselian Ω inst_2))
                          (@instIsNoetherianRingOfIsArtinianRing Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2))
                            (@instIsArtinianOfIsSemisimpleModuleOfFinite Ω
                              (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)) Ω
                              (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)))
                              (@Semiring.toModule Ω
                                (@Ring.toSemiring Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2))))
                              (@IsSemisimpleRing.isSemisimpleModule Ω
                                (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)) Ω
                                (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)))
                                (@Semiring.toModule Ω
                                  (@Ring.toSemiring Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2))))
                                (@instIsSemisimpleModuleOfIsSimpleModule Ω
                                  (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)) Ω
                                  (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)))
                                  (@Semiring.toModule Ω
                                    (@Ring.toSemiring Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2))))
                                  (@instIsSimpleModule Ω (@Field.toDivisionRing Ω inst_2))))
                              (@Module.Invertible.instFinite Ω Ω (@Semifield.toCommSemiring Ω (@Field.toSemifield Ω inst_2))
                                (@AddCommGroup.toAddCommMonoid Ω
                                  (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2))))
                                (@Semiring.toModule Ω
                                  (@Ring.toSemiring Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2))))
                                (@Module.Invertible.inst Ω (@Semifield.toCommSemiring Ω (@Field.toSemifield Ω inst_2))))))
                          (@UpperTheory.V.Alg.IsCO.complete Ω Ω (@Field.toCommRing Ω inst_2)

                            (@HenselianLocalRing.toIsLocalRing Ω (@Field.toCommRing Ω inst_2) (@Field.henselian Ω inst_2))
                            (@Field.toCommRing Ω inst_2)
                            (@Algebra.id Ω (@CommRing.toCommSemiring Ω (@Field.toCommRing Ω inst_2)))
                            (@UpperTheory.V.Alg.IsCO.self Ω (@Field.toCommRing Ω inst_2)
                              (@HenselianLocalRing.toIsLocalRing Ω (@Field.toCommRing Ω inst_2) (@Field.henselian Ω inst_2))
                              (@instIsNoetherianRingOfIsArtinianRing Ω
                                (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2))
                                (@instIsArtinianOfIsSemisimpleModuleOfFinite Ω
                                  (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)) Ω
                                  (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)))
                                  (@Semiring.toModule Ω
                                    (@Ring.toSemiring Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2))))
                                  (@IsSemisimpleRing.isSemisimpleModule Ω
                                    (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)) Ω
                                    (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)))
                                    (@Semiring.toModule Ω
                                      (@Ring.toSemiring Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2))))
                                    (@instIsSemisimpleModuleOfIsSimpleModule Ω
                                      (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)) Ω
                                      (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)))
                                      (@Semiring.toModule Ω
                                        (@Ring.toSemiring Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2))))
                                      (@instIsSimpleModule Ω (@Field.toDivisionRing Ω inst_2))))
                                  (@Module.Invertible.instFinite Ω Ω
                                    (@Semifield.toCommSemiring Ω (@Field.toSemifield Ω inst_2))
                                    (@AddCommGroup.toAddCommMonoid Ω
                                      (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2))))
                                    (@Semiring.toModule Ω
                                      (@Ring.toSemiring Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2))))
                                    (@Module.Invertible.inst Ω
                                      (@Semifield.toCommSemiring Ω (@Field.toSemifield Ω inst_2))))))
                              (@instIsAdicCompleteMaximalIdealOfIsArtinianRing Ω (@Field.toCommRing Ω inst_2)
                                (@instIsArtinianOfIsSemisimpleModuleOfFinite Ω
                                  (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)) Ω
                                  (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)))
                                  (@Semiring.toModule Ω
                                    (@CommSemiring.toSemiring Ω (@CommRing.toCommSemiring Ω (@Field.toCommRing Ω inst_2))))
                                  (@IsSemisimpleRing.isSemisimpleModule Ω
                                    (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)) Ω
                                    (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)))
                                    (@Semiring.toModule Ω
                                      (@CommSemiring.toSemiring Ω
                                        (@CommRing.toCommSemiring Ω (@Field.toCommRing Ω inst_2))))
                                    (@instIsSemisimpleModuleOfIsSimpleModule Ω
                                      (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)) Ω
                                      (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)))
                                      (@Semiring.toModule Ω
                                        (@Ring.toSemiring Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2))))
                                      (@instIsSimpleModule Ω (@Field.toDivisionRing Ω inst_2))))
                                  (@Module.Invertible.instFinite Ω Ω
                                    (@Semifield.toCommSemiring Ω (@Field.toSemifield Ω inst_2))
                                    (@AddCommGroup.toAddCommMonoid Ω
                                      (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2))))
                                    (@Semiring.toModule Ω
                                      (@CommSemiring.toSemiring Ω
                                        (@CommRing.toCommSemiring Ω (@Field.toCommRing Ω inst_2))))
                                    (@Module.Invertible.inst Ω
                                      (@Semifield.toCommSemiring Ω (@Field.toSemifield Ω inst_2)))))
                                (@HenselianLocalRing.toIsLocalRing Ω (@Field.toCommRing Ω inst_2)
                                  (@Field.henselian Ω inst_2))))))))

                    (@Module.Free.of_divisionRing F Ω (@Field.toDivisionRing F inst)
                      (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)))
                      (@Algebra.toModule F Ω (@CommRing.toCommSemiring F (@Field.toCommRing F inst))
                        (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))
                        inst_3)))))))]
      (A : @ValuationSubring Ω inst_2)
      (v :
        @IsDedekindDomain.HeightOneSpectrum (@NumberField.RingOfIntegers F inst)
          (@NumberField.instCommRingRingOfIntegers F inst))
      (C : Type) [inst_5 : CommGroup C] [Finite C]
      (χ :
        @MonoidHom (↥(@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A)) C
          (@MulOneClass.toMulOne (↥(@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
            (@Monoid.toMulOneClass (↥(@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
              (@DivInvMonoid.toMonoid (↥(@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
                (@Group.toDivInvMonoid (↥(@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
                  (@Subgroup.toGroup (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                    (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                      (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))
                      inst_3)
                    (@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))))))
          (@MulOneClass.toMulOne C
            (@Monoid.toMulOneClass C (@DivInvMonoid.toMonoid C (@Group.toDivInvMonoid C (@CommGroup.toGroup C inst_5)))))),
      @UpperTheory.Reformulated.B.RootEquality.IsPlaceOver F Ω inst inst_2 inst_3 A v →
        @IsOpen (↥(@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
            (@instTopologicalSpaceSubtype (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
              (fun (x : @UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3) ↦
                @Membership.mem (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                  (@Subgroup (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                    (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                      (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))
                      inst_3))
                  (@SetLike.instMembership
                    (@Subgroup (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                      (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                        (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))
                        inst_3))
                    (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                    (@Subgroup.instSetLike (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                      (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                        (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))
                        inst_3)))
                  (@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A) x)
              (@krullTopology F Ω inst inst_2 inst_3))
            (@SetLike.coe
              (@Subgroup (↥(@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
                (@Subgroup.toGroup (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                  (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                    (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2))) inst_3)
                  (@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A)))
              (↥(@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
              (@Subgroup.instSetLike (↥(@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
                (@Subgroup.toGroup (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                  (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                    (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2))) inst_3)
                  (@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A)))
              (@MonoidHom.ker (↥(@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
                (@Subgroup.toGroup (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                  (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                    (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2))) inst_3)

                  (@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
                C
                (@Monoid.toMulOneClass C (@DivInvMonoid.toMonoid C (@Group.toDivInvMonoid C (@CommGroup.toGroup C inst_5))))
                χ)) →
          (Nat.card C).Coprime l →
            @UpperTheory.Reformulated.B.RootEquality.UnrCount l (↥(@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
              (@Subgroup.toGroup (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                  (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2))) inst_3)
                (@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
              (@instTopologicalSpaceSubtype (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                (fun (x : @UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3) ↦
                  @Membership.mem (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                    (@Subgroup (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                      (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                        (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))
                        inst_3))
                    (@SetLike.instMembership
                      (@Subgroup (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                        (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                          (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))
                          inst_3))
                      (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                      (@Subgroup.instSetLike (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                        (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                          (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))
                          inst_3)))
                    (@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A) x)
                (@krullTopology F Ω inst inst_2 inst_3))
              (@Min.min
                (@Subgroup (↥(@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
                  (@Subgroup.toGroup (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                    (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                      (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))
                      inst_3)
                    (@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A)))
                (@Subgroup.instMin (↥(@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
                  (@Subgroup.toGroup (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                    (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                      (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))
                      inst_3)
                    (@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A)))
                (@Subgroup.subgroupOf (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                  (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                    (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2))) inst_3)
                  (@UpperTheory.Reformulated.B.RootEquality.Ine F Ω inst inst_1 inst_2 inst_3 A) (@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
                (@MonoidHom.ker (↥(@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
                  (@Subgroup.toGroup (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                    (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                      (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))
                      inst_3)
                    (@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
                  C
                  (@Monoid.toMulOneClass C
                    (@DivInvMonoid.toMonoid C (@Group.toDivInvMonoid C (@CommGroup.toGroup C inst_5))))
                  χ)) := by sorry
