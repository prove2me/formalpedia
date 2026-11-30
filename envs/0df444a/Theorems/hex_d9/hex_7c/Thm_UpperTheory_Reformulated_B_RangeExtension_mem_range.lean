-- Prove2me | Theorems.hex_d9.hex_7c.Thm_UpperTheory_Reformulated_B_RangeExtension_mem_range
-- name    : UpperTheory.Reformulated.B.RangeExtension.mem_range
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:49.651397+00:00
-- url     : https://prove2.me/theorems/d97c4b24-9c23-4f12-b3c5-03a71eab2926
-- title:
--   Range Extension: mem range
-- statement:
--   The Range Extension construction uses the mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/RangeExtension.lean#L72-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/RangeExtension.lean#L72-L165

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_ef.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCptGen
import Definitions.hex_e6.hex_3f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RangeExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.RangeExtension.mem_range :
    ∀ {X : AlgebraicGeometry.Scheme} {Ω : Type} [inst : Field Ω]
      {ξ :
        @Quiver.Hom AlgebraicGeometry.Scheme
          (@CategoryTheory.ReflQuiver.toQuiver AlgebraicGeometry.Scheme
            (@CategoryTheory.catToReflQuiver AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.instCategory))
          (AlgebraicGeometry.Spec (@CommRingCat.of Ω (@Field.toCommRing Ω inst))) X},
      @GlobalTheory.CompanionTheory.Ar.IsCptGen X Ω inst ξ →
        ∀ {U : X.Opens},
          @AlgebraicGeometry.IsAffineOpen X U →
            ∀ {R : Type} [inst_1 : CommRing R]
              (φ :
                @RingHom R Ω
                  (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_1)))
                  (@Semiring.toNonAssocSemiring Ω
                    (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst)))))
              (x :
                @Quiver.Hom AlgebraicGeometry.Scheme
                  (@CategoryTheory.ReflQuiver.toQuiver AlgebraicGeometry.Scheme
                    (@CategoryTheory.catToReflQuiver AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.instCategory))
                  (AlgebraicGeometry.Spec (@CommRingCat.of R inst_1)) X),
              @Eq
                  (@Quiver.Hom AlgebraicGeometry.Scheme
                    (@CategoryTheory.CategoryStruct.toQuiver AlgebraicGeometry.Scheme
                      (@CategoryTheory.Category.toCategoryStruct AlgebraicGeometry.Scheme
                        AlgebraicGeometry.Scheme.instCategory))
                    (@ReciprocityTheory.ChartRestriction.G.Geo.Tor.Sp Ω (@Field.toCommRing Ω inst)) X)
                  (@CategoryTheory.CategoryStruct.comp AlgebraicGeometry.Scheme
                    (@CategoryTheory.Category.toCategoryStruct AlgebraicGeometry.Scheme
                      AlgebraicGeometry.Scheme.instCategory)
                    (@ReciprocityTheory.ChartRestriction.G.Geo.Tor.Sp Ω (@Field.toCommRing Ω inst)) (@ReciprocityTheory.ChartRestriction.G.Geo.Tor.Sp R inst_1) X
                    (@ReciprocityTheory.ChartRestriction.G.Geo.Tor.spMap R Ω inst_1 (@Field.toCommRing Ω inst) φ) x)
                  ξ →
                (∀ (z : ↥(AlgebraicGeometry.Spec (@CommRingCat.of R inst_1))),
                    @Membership.mem (↥X) X.Opens
                      (@SetLike.instMembership X.Opens (↥X)
                        (@TopologicalSpace.Opens.instSetLike (↥X)
                          (@AlgebraicGeometry.SheafedSpace.instTopologicalSpaceCarrierCarrier CommRingCat
                            CommRingCat.instCategory X.toSheafedSpace)))
                      U (x z)) →
                  ∀ (q : @GlobalTheory.CompanionTheory.Ar.Cpt X Ω inst ξ),
                    @Membership.mem (↥X) X.Opens
                        (@SetLike.instMembership X.Opens (↥X)
                          (@TopologicalSpace.Opens.instSetLike (↥X)
                            (@AlgebraicGeometry.SheafedSpace.instTopologicalSpaceCarrierCarrier CommRingCat
                              CommRingCat.instCategory X.toSheafedSpace)))
                        U
                        (@Subtype.val (↥X)
                          (fun (p : ↥X) ↦
                            @Specializes (↥X)
                              (@AlgebraicGeometry.SheafedSpace.instTopologicalSpaceCarrierCarrier CommRingCat
                                CommRingCat.instCategory X.toSheafedSpace)
                              (@GlobalTheory.CompanionTheory.Ar.genPt X Ω inst ξ) p)
                          q) →
                      (∀ (a : R),
                          @Membership.mem Ω
                            (@Subring Ω
                              (@NonAssocCommRing.toNonAssocRing Ω
                                (@CommRing.toNonAssocCommRing Ω (@Field.toCommRing Ω inst))))
                            (@SetLike.instMembership
                              (@Subring Ω
                                (@NonAssocCommRing.toNonAssocRing Ω
                                  (@CommRing.toNonAssocCommRing Ω (@Field.toCommRing Ω inst))))
                              Ω
                              (@Subring.instSetLike Ω
                                (@NonAssocCommRing.toNonAssocRing Ω
                                  (@CommRing.toNonAssocCommRing Ω (@Field.toCommRing Ω inst)))))
                            (@GlobalTheory.CompanionTheory.Ar.regAt X Ω inst ξ q)
                            (@DFunLike.coe
                              (@RingHom R Ω
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_1)))
                                (@Semiring.toNonAssocSemiring Ω
                                  (@DivisionSemiring.toSemiring Ω
                                    (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst)))))
                              R (fun (x : R) ↦ Ω)
                              (@RingHom.instFunLike R Ω
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_1)))
                                (@Semiring.toNonAssocSemiring Ω
                                  (@DivisionSemiring.toSemiring Ω
                                    (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst)))))
                              φ a)) →
                        @Membership.mem (↥X) (Set ↥X) (@Set.instMembership ↥X)
                          (@Set.range ↥X ↥(AlgebraicGeometry.Spec (@CommRingCat.of R inst_1)) ⇑x)
                          (@Subtype.val (↥X)
                            (fun (p : ↥X) ↦
                              @Specializes (↥X)
                                (@AlgebraicGeometry.SheafedSpace.instTopologicalSpaceCarrierCarrier CommRingCat
                                  CommRingCat.instCategory X.toSheafedSpace)
                                (@GlobalTheory.CompanionTheory.Ar.genPt X Ω inst ξ) p)
                            q) := by sorry
