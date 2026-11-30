-- Prove2me | Theorems.hex_89.hex_24.Thm_UpperTheory_Reformulated_B_Yha7_main
-- name    : UpperTheory.Reformulated.B.Yha7.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:25:52.776261+00:00
-- url     : https://prove2.me/theorems/8924877e-5ff8-5c45-8377-bc62df5f5b1f
-- title:
--   Yha7: main
-- statement:
--   The Yha7 construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsRestMore.lean#L24-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsRestMore.lean#L24-L138

import Mathlib
import Definitions.hex_d1.hex_4e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsRestMore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Yha7.main :
    ∀ {I : Type} [inst : Fintype I] [DecidableEq I] (A : Matrix I I Complex),
      @Matrix.PosDef I Complex Complex.instRing Complex.partialOrder Complex.instStarRing A →
        ∃ (l : Real),
          And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) l)
            (∀ (x : I → Complex),
              @LE.le Real Real.instLE
                (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l
                  (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))
                    (@Norm.norm (I → Complex)
                      (@NormedRing.toNorm (I → Complex)
                        (@Pi.normedRing I (fun (a : I) ↦ Complex) inst fun (i : I) ↦
                          @CStarAlgebra.toNormedRing Complex
                            (@CommCStarAlgebra.toCStarAlgebra Complex instCommCStarAlgebraComplex)))
                      x)
                    (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))
                (@DFunLike.coe
                  (@AddMonoidHom Complex Real
                    (@AddZero.mk Complex
                      (@AddMonoid.toZero Complex
                        (@AddCommMonoid.toAddMonoid Complex
                          (@Semiring.toAddCommMonoid Complex
                            (@Ring.toSemiring Complex
                              (@CommRing.toRing Complex
                                (@Field.toCommRing Complex
                                  (@NormedField.toField Complex
                                    (@DenselyNormedField.toNormedField Complex
                                      (@RCLike.toDenselyNormedField Complex Complex.instRCLike)))))))))
                      (@AddSemigroup.toAdd Complex
                        (@AddMonoid.toAddSemigroup Complex
                          (@AddCommMonoid.toAddMonoid Complex
                            (@Semiring.toAddCommMonoid Complex
                              (@Ring.toSemiring Complex
                                (@CommRing.toRing Complex
                                  (@Field.toCommRing Complex
                                    (@NormedField.toField Complex
                                      (@DenselyNormedField.toNormedField Complex
                                        (@RCLike.toDenselyNormedField Complex Complex.instRCLike)))))))))))
                    (@AddZeroClass.toAddZero Real (@AddMonoid.toAddZeroClass Real Real.instAddMonoid)))
                  Complex (fun (x : Complex) ↦ Real)
                  (@AddMonoidHom.instFunLike Complex Real
                    (@AddZero.mk Complex
                      (@AddMonoid.toZero Complex
                        (@AddCommMonoid.toAddMonoid Complex
                          (@Semiring.toAddCommMonoid Complex
                            (@Ring.toSemiring Complex
                              (@CommRing.toRing Complex
                                (@Field.toCommRing Complex
                                  (@NormedField.toField Complex
                                    (@DenselyNormedField.toNormedField Complex
                                      (@RCLike.toDenselyNormedField Complex Complex.instRCLike)))))))))
                      (@AddSemigroup.toAdd Complex
                        (@AddMonoid.toAddSemigroup Complex
                          (@AddCommMonoid.toAddMonoid Complex
                            (@Semiring.toAddCommMonoid Complex
                              (@Ring.toSemiring Complex
                                (@CommRing.toRing Complex
                                  (@Field.toCommRing Complex
                                    (@NormedField.toField Complex
                                      (@DenselyNormedField.toNormedField Complex
                                        (@RCLike.toDenselyNormedField Complex Complex.instRCLike)))))))))))
                    (@AddZeroClass.toAddZero Real (@AddMonoid.toAddZeroClass Real Real.instAddMonoid)))
                  (@RCLike.re Complex Complex.instRCLike)
                  (@dotProduct I Complex inst Complex.instMul Complex.instAddCommMonoid
                    (@Star.star (I → Complex)
                      (@Pi.instStarForall I (fun (a : I) ↦ Complex) fun (i : I) ↦
                        @InvolutiveStar.toStar Complex
                          (@StarAddMonoid.toInvolutiveStar Complex
                            (@AddCommMonoid.toAddMonoid Complex
                              (@NonUnitalNonAssocSemiring.toAddCommMonoid Complex
                                (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring Complex
                                  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing Complex
                                    (@NonUnitalCommRing.toNonUnitalNonAssocCommRing Complex
                                      Complex.instNonUnitalCommRing)))))
                            (@StarRing.toStarAddMonoid Complex
                              (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring Complex
                                (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing Complex
                                  (@NonUnitalCommRing.toNonUnitalNonAssocCommRing Complex Complex.instNonUnitalCommRing)))
                              Complex.instStarRing)))
                      x)
                    (@Matrix.mulVec I I Complex
                      (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring Complex
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing Complex
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing Complex Complex.instNonUnitalCommRing)))
                      inst A x)))) := by sorry
