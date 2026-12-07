-- Prove2me | Theorems.hex_c9.hex_6e.Thm_UpperTheory_Reformulated_B_Gr34_mem_UC
-- name    : UpperTheory.Reformulated.B.Gr34.mem_UC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:16:14.966922+00:00
-- url     : https://prove2.me/theorems/c96e3bd5-933c-5656-9140-7c6b3f8c97b0
-- title:
--   Gr34: mem UC
-- statement:
--   The Gr34 construction uses the mem UC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FixPiIff.lean#L29-L8029
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FixPiIff.lean#L29-L8029

import Mathlib
import Definitions.hex_5a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HeckePairTop
import Definitions.hex_b5.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_Classical
import Definitions.hex_a7.hex_95.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_LevelModule
import Definitions.hex_43.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ContinuousResP
import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_ContinuousTorusCharacter
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_aa.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_ActUVariableEqPow
import Definitions.hex_45.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwThetaEx
import Definitions.hex_2b.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwHkApply
import Definitions.hex_e7.hex_6f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FixedSubgroup
import Definitions.hex_3a.hex_77.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FixPiIff
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Gr34.mem_UC :
    ∀ {L : Type} [inst : Field L] [inst_1 : @NumberField L inst] {n q : Nat} {w : Fin q → @UpperTheory.V.W.Plc L inst}
      {A M : Type} [inst_2 : CommRing A] [inst_3 : AddCommGroup M]
      [inst_4 :
        @_root_.Module A M (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
          (@AddCommGroup.toAddCommMonoid M inst_3)]
      (ρ :
        @Representation A (@UpperTheory.V.Hi.GV L inst inst_1 n (Fin q) w) M
          (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
          (@Pi.monoid (Fin q) (fun (v : Fin q) ↦ @UpperTheory.V.Hi.GLw L inst inst_1 n (w v)) fun (i : Fin q) ↦
            @Units.instMonoid
              (Matrix (Fin n) (Fin n)
                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                  (@NumberField.instCommRingRingOfIntegers L inst)
                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i)))
              (@Semiring.toMonoid
                (Matrix (Fin n) (Fin n)
                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                    (@NumberField.instCommRingRingOfIntegers L inst)
                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i)))
                (@Matrix.semiring (Fin n)
                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                    (@NumberField.instCommRingRingOfIntegers L inst)
                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i))
                  (@DivisionSemiring.toSemiring
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i))
                    (@Semifield.toDivisionSemiring
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i))
                      (@Field.toSemifield
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i)))))
                  (Fin.fintype n) (instDecidableEqFin n))))
          (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)
      (C :
        (j : Fin q) →
          @Subgroup
            (@Units
              (@IsLocalRing.ResidueField
                (↥(@Valuation.integer
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@ValuativeRel.ValueGroupWithZero
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Ring.toSemiring
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                      (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                    (@DivisionRing.toRing
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Field.toDivisionRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                    (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Ring.toSemiring
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                      (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                    (@ValuativeRel.valuation
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@DivisionRing.toRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toDivisionRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                (@Subring.toCommRing
                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                    (@NumberField.instCommRingRingOfIntegers L inst)
                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                  (@Field.toCommRing
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                  (@Valuation.integer
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@ValuativeRel.ValueGroupWithZero
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Ring.toSemiring
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                      (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                    (@DivisionRing.toRing
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Field.toDivisionRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                    (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Ring.toSemiring
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                      (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                    (@ValuativeRel.valuation
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@DivisionRing.toRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toDivisionRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                (@IsDiscreteValuationRing.toIsLocalRing
                  (↥(@Valuation.integer
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@ValuativeRel.ValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@DivisionRing.toRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toDivisionRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@ValuativeRel.valuation
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                  (@Subring.toCommRing
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@Field.toCommRing
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                    (@Valuation.integer
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@ValuativeRel.ValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@DivisionRing.toRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toDivisionRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@ValuativeRel.valuation
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                  (@Subring.instIsDomainSubtypeMem
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@DivisionRing.toRing
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Field.toDivisionRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                    (@instIsDomain
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Field.toSemifield
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                    (@Valuation.integer
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@ValuativeRel.ValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@DivisionRing.toRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toDivisionRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@ValuativeRel.valuation
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                  (@IsNonarchimedeanLocalField.instIsDiscreteValuationRingSubtypeMemSubringIntegerValueGroupWithZeroValuation
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@GlobalTheory.LocalData.complRel L inst inst_1 (w j))
                    (@UniformSpace.toTopologicalSpace
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instUniformSpace
                        (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                    (@GlobalTheory.LocalData.isLocalField L inst inst_1 (w j)))))
              (@Semiring.toMonoid
                (@IsLocalRing.ResidueField
                  (↥(@Valuation.integer
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@ValuativeRel.ValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@DivisionRing.toRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toDivisionRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@ValuativeRel.valuation
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                  (@Subring.toCommRing
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@Field.toCommRing
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                    (@Valuation.integer
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@ValuativeRel.ValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@DivisionRing.toRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toDivisionRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@ValuativeRel.valuation
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                  (@IsDiscreteValuationRing.toIsLocalRing
                    (↥(@Valuation.integer
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@ValuativeRel.ValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@ValuativeRel.valuation
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                    (@Subring.toCommRing
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Field.toCommRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                      (@Valuation.integer
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@ValuativeRel.ValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@ValuativeRel.valuation
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                    (@Subring.instIsDomainSubtypeMem
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@DivisionRing.toRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toDivisionRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@instIsDomain
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toSemifield
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@Valuation.integer
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@ValuativeRel.ValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@ValuativeRel.valuation
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                    (@IsNonarchimedeanLocalField.instIsDiscreteValuationRingSubtypeMemSubringIntegerValueGroupWithZeroValuation
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@GlobalTheory.LocalData.complRel L inst inst_1 (w j))
                      (@UniformSpace.toTopologicalSpace
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instUniformSpace
                          (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                      (@GlobalTheory.LocalData.isLocalField L inst inst_1 (w j)))))
                (@DivisionSemiring.toSemiring
                  (@IsLocalRing.ResidueField
                    (↥(@Valuation.integer
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@ValuativeRel.ValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@ValuativeRel.valuation
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                    (@Subring.toCommRing
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Field.toCommRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                      (@Valuation.integer
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@ValuativeRel.ValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@ValuativeRel.valuation
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                    (@IsDiscreteValuationRing.toIsLocalRing
                      (↥(@Valuation.integer
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@ValuativeRel.ValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@ValuativeRel.valuation
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                      (@Subring.toCommRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toCommRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                        (@Valuation.integer
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@ValuativeRel.ValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@ValuativeRel.valuation
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                      (@Subring.instIsDomainSubtypeMem
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@instIsDomain
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toSemifield
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@Valuation.integer
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@ValuativeRel.ValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@ValuativeRel.valuation
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                      (@IsNonarchimedeanLocalField.instIsDiscreteValuationRingSubtypeMemSubringIntegerValueGroupWithZeroValuation
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j))
                        (@UniformSpace.toTopologicalSpace
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instUniformSpace
                            (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                        (@GlobalTheory.LocalData.isLocalField L inst inst_1 (w j)))))
                  (@Semifield.toDivisionSemiring
                    (@IsLocalRing.ResidueField
                      (↥(@Valuation.integer
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@ValuativeRel.ValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@ValuativeRel.valuation
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                      (@Subring.toCommRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toCommRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                        (@Valuation.integer
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@ValuativeRel.ValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@ValuativeRel.valuation
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                      (@IsDiscreteValuationRing.toIsLocalRing
                        (↥(@Valuation.integer
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@ValuativeRel.ValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@ValuativeRel.valuation
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                        (@Subring.toCommRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toCommRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                          (@Valuation.integer
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@ValuativeRel.ValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@ValuativeRel.valuation
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                        (@Subring.instIsDomainSubtypeMem
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@instIsDomain
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toSemifield
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@Valuation.integer
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@ValuativeRel.ValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@ValuativeRel.valuation
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                        (@IsNonarchimedeanLocalField.instIsDiscreteValuationRingSubtypeMemSubringIntegerValueGroupWithZeroValuation
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j))
                          (@UniformSpace.toTopologicalSpace
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instUniformSpace
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                          (@GlobalTheory.LocalData.isLocalField L inst inst_1 (w j)))))
                    (@Field.toSemifield
                      (@IsLocalRing.ResidueField
                        (↥(@Valuation.integer
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@ValuativeRel.ValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@ValuativeRel.valuation
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                        (@Subring.toCommRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toCommRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                          (@Valuation.integer
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@ValuativeRel.ValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@ValuativeRel.valuation
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                        (@IsDiscreteValuationRing.toIsLocalRing
                          (↥(@Valuation.integer
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@ValuativeRel.ValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@ValuativeRel.valuation
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                          (@Subring.toCommRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toCommRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                            (@Valuation.integer
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@ValuativeRel.ValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@ValuativeRel.valuation
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                          (@Subring.instIsDomainSubtypeMem
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@instIsDomain
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toSemifield
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@Valuation.integer
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@ValuativeRel.ValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@ValuativeRel.valuation
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                          (@IsNonarchimedeanLocalField.instIsDiscreteValuationRingSubtypeMemSubringIntegerValueGroupWithZeroValuation
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j))
                            (@UniformSpace.toTopologicalSpace
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instUniformSpace
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                            (@GlobalTheory.LocalData.isLocalField L inst inst_1 (w j)))))
                      (@IsLocalRing.ResidueField.field
                        (↥(@Valuation.integer
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@ValuativeRel.ValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@ValuativeRel.valuation
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                        (@Subring.toCommRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toCommRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                          (@Valuation.integer
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@ValuativeRel.ValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@ValuativeRel.valuation
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                        (@IsDiscreteValuationRing.toIsLocalRing
                          (↥(@Valuation.integer
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@ValuativeRel.ValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@ValuativeRel.valuation
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                          (@Subring.toCommRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toCommRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                            (@Valuation.integer
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@ValuativeRel.ValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@ValuativeRel.valuation
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                          (@Subring.instIsDomainSubtypeMem
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@instIsDomain
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toSemifield
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@Valuation.integer
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@ValuativeRel.ValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@ValuativeRel.valuation
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                          (@IsNonarchimedeanLocalField.instIsDiscreteValuationRingSubtypeMemSubringIntegerValueGroupWithZeroValuation
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j))
                            (@UniformSpace.toTopologicalSpace
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instUniformSpace
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                            (@GlobalTheory.LocalData.isLocalField L inst inst_1 (w j))))))))))
            (@Units.instGroup
              (@IsLocalRing.ResidueField
                (↥(@Valuation.integer
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@ValuativeRel.ValueGroupWithZero
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Ring.toSemiring
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                      (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                    (@DivisionRing.toRing
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Field.toDivisionRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                    (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Ring.toSemiring
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                      (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                    (@ValuativeRel.valuation
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@DivisionRing.toRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toDivisionRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                (@Subring.toCommRing
                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                    (@NumberField.instCommRingRingOfIntegers L inst)
                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                  (@Field.toCommRing
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                  (@Valuation.integer
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@ValuativeRel.ValueGroupWithZero
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Ring.toSemiring
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                      (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                    (@DivisionRing.toRing
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Field.toDivisionRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                    (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Ring.toSemiring
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                      (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                    (@ValuativeRel.valuation
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@DivisionRing.toRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toDivisionRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                (@IsDiscreteValuationRing.toIsLocalRing
                  (↥(@Valuation.integer
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@ValuativeRel.ValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@DivisionRing.toRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toDivisionRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@ValuativeRel.valuation
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                  (@Subring.toCommRing
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@Field.toCommRing
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                    (@Valuation.integer
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@ValuativeRel.ValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@DivisionRing.toRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toDivisionRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@ValuativeRel.valuation
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                  (@Subring.instIsDomainSubtypeMem
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@DivisionRing.toRing
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Field.toDivisionRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                    (@instIsDomain
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Field.toSemifield
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                    (@Valuation.integer
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@ValuativeRel.ValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@DivisionRing.toRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toDivisionRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@ValuativeRel.valuation
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                  (@IsNonarchimedeanLocalField.instIsDiscreteValuationRingSubtypeMemSubringIntegerValueGroupWithZeroValuation
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@GlobalTheory.LocalData.complRel L inst inst_1 (w j))
                    (@UniformSpace.toTopologicalSpace
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instUniformSpace
                        (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                    (@GlobalTheory.LocalData.isLocalField L inst inst_1 (w j)))))
              (@Semiring.toMonoid
                (@IsLocalRing.ResidueField
                  (↥(@Valuation.integer
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@ValuativeRel.ValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@DivisionRing.toRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toDivisionRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@ValuativeRel.valuation
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                  (@Subring.toCommRing
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@Field.toCommRing
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                    (@Valuation.integer
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@ValuativeRel.ValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@DivisionRing.toRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toDivisionRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@ValuativeRel.valuation
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                  (@IsDiscreteValuationRing.toIsLocalRing
                    (↥(@Valuation.integer
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@ValuativeRel.ValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@ValuativeRel.valuation
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                    (@Subring.toCommRing
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Field.toCommRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                      (@Valuation.integer
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@ValuativeRel.ValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@ValuativeRel.valuation
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                    (@Subring.instIsDomainSubtypeMem
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@DivisionRing.toRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toDivisionRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@instIsDomain
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toSemifield
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@Valuation.integer
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@ValuativeRel.ValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@ValuativeRel.valuation
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                    (@IsNonarchimedeanLocalField.instIsDiscreteValuationRingSubtypeMemSubringIntegerValueGroupWithZeroValuation
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@GlobalTheory.LocalData.complRel L inst inst_1 (w j))
                      (@UniformSpace.toTopologicalSpace
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instUniformSpace
                          (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                      (@GlobalTheory.LocalData.isLocalField L inst inst_1 (w j)))))
                (@DivisionSemiring.toSemiring
                  (@IsLocalRing.ResidueField
                    (↥(@Valuation.integer
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@ValuativeRel.ValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@ValuativeRel.valuation
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                    (@Subring.toCommRing
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Field.toCommRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                      (@Valuation.integer
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@ValuativeRel.ValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@ValuativeRel.valuation
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                    (@IsDiscreteValuationRing.toIsLocalRing
                      (↥(@Valuation.integer
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@ValuativeRel.ValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@ValuativeRel.valuation
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                      (@Subring.toCommRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toCommRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                        (@Valuation.integer
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@ValuativeRel.ValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@ValuativeRel.valuation
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                      (@Subring.instIsDomainSubtypeMem
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@instIsDomain
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toSemifield
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@Valuation.integer
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@ValuativeRel.ValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@ValuativeRel.valuation
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                      (@IsNonarchimedeanLocalField.instIsDiscreteValuationRingSubtypeMemSubringIntegerValueGroupWithZeroValuation
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j))
                        (@UniformSpace.toTopologicalSpace
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instUniformSpace
                            (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                        (@GlobalTheory.LocalData.isLocalField L inst inst_1 (w j)))))
                  (@Semifield.toDivisionSemiring
                    (@IsLocalRing.ResidueField
                      (↥(@Valuation.integer
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@ValuativeRel.ValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@ValuativeRel.valuation
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                      (@Subring.toCommRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toCommRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                        (@Valuation.integer
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@ValuativeRel.ValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@ValuativeRel.valuation
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                      (@IsDiscreteValuationRing.toIsLocalRing
                        (↥(@Valuation.integer
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@ValuativeRel.ValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@ValuativeRel.valuation
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                        (@Subring.toCommRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toCommRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                          (@Valuation.integer
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@ValuativeRel.ValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@ValuativeRel.valuation
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                        (@Subring.instIsDomainSubtypeMem
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@instIsDomain
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toSemifield
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@Valuation.integer
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@ValuativeRel.ValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@ValuativeRel.valuation
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                        (@IsNonarchimedeanLocalField.instIsDiscreteValuationRingSubtypeMemSubringIntegerValueGroupWithZeroValuation
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j))
                          (@UniformSpace.toTopologicalSpace
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instUniformSpace
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                          (@GlobalTheory.LocalData.isLocalField L inst inst_1 (w j)))))
                    (@Field.toSemifield
                      (@IsLocalRing.ResidueField
                        (↥(@Valuation.integer
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@ValuativeRel.ValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@ValuativeRel.valuation
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                        (@Subring.toCommRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toCommRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                          (@Valuation.integer
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@ValuativeRel.ValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@ValuativeRel.valuation
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                        (@IsDiscreteValuationRing.toIsLocalRing
                          (↥(@Valuation.integer
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@ValuativeRel.ValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@ValuativeRel.valuation
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                          (@Subring.toCommRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toCommRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                            (@Valuation.integer
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@ValuativeRel.ValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@ValuativeRel.valuation
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                          (@Subring.instIsDomainSubtypeMem
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@instIsDomain
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toSemifield
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@Valuation.integer
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@ValuativeRel.ValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@ValuativeRel.valuation
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                          (@IsNonarchimedeanLocalField.instIsDiscreteValuationRingSubtypeMemSubringIntegerValueGroupWithZeroValuation
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j))
                            (@UniformSpace.toTopologicalSpace
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instUniformSpace
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                            (@GlobalTheory.LocalData.isLocalField L inst inst_1 (w j)))))
                      (@IsLocalRing.ResidueField.field
                        (↥(@Valuation.integer
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@ValuativeRel.ValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@ValuativeRel.valuation
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                        (@Subring.toCommRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toCommRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                          (@Valuation.integer
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@ValuativeRel.ValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@ValuativeRel.valuation
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                        (@IsDiscreteValuationRing.toIsLocalRing
                          (↥(@Valuation.integer
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@ValuativeRel.ValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@ValuativeRel.valuation
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                          (@Subring.toCommRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toCommRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                            (@Valuation.integer
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@ValuativeRel.ValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@ValuativeRel.valuation
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                          (@Subring.instIsDomainSubtypeMem
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@instIsDomain
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toSemifield
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@Valuation.integer
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@ValuativeRel.ValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@ValuativeRel.valuation
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                          (@IsNonarchimedeanLocalField.instIsDiscreteValuationRingSubtypeMemSubringIntegerValueGroupWithZeroValuation
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j))
                            (@UniformSpace.toTopologicalSpace
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instUniformSpace
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                            (@GlobalTheory.LocalData.isLocalField L inst inst_1 (w j)))))))))))
      (m : M),
      Iff
        (@Membership.mem M
          (@Submodule A M (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
            (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)
          (@SetLike.instMembership
            (@Submodule A M (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
              (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)
            M
            (@Submodule.setLike A M (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
              (@AddCommGroup.toAddCommMonoid M inst_3) inst_4))
          (@UpperTheory.V.Hi.fixd A (@UpperTheory.V.Hi.GV L inst inst_1 n (Fin q) w) M inst_2
            (@Pi.group (Fin q) (fun (v : Fin q) ↦ @UpperTheory.V.Hi.GLw L inst inst_1 n (w v)) fun (i : Fin q) ↦
              @Units.instGroup
                (Matrix (Fin n) (Fin n)
                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                    (@NumberField.instCommRingRingOfIntegers L inst)
                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i)))
                (@Semiring.toMonoid
                  (Matrix (Fin n) (Fin n)
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i)))
                  (@Matrix.semiring (Fin n)
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i))
                    (@DivisionSemiring.toSemiring
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i))
                      (@Semifield.toDivisionSemiring
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i))
                        (@Field.toSemifield
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i)))))
                    (Fin.fintype n) (instDecidableEqFin n))))
            inst_3 inst_4 ρ (@UpperTheory.V.Pa.Lev.UC L inst inst_1 q n w C))
          m)
        (∀ (j : Fin q),
          @Membership.mem M
            (@Submodule A M (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
              (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)
            (@SetLike.instMembership
              (@Submodule A M (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
                (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)
              M
              (@Submodule.setLike A M (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
                (@AddCommGroup.toAddCommMonoid M inst_3) inst_4))
            (@UpperTheory.V.Hi.fixd A (@UpperTheory.V.Hi.GLw L inst inst_1 n (w j)) M inst_2
              (@Units.instGroup
                (Matrix (Fin n) (Fin n)
                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                    (@NumberField.instCommRingRingOfIntegers L inst)
                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                (@Semiring.toMonoid
                  (Matrix (Fin n) (Fin n)
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                  (@Matrix.semiring (Fin n)
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@DivisionSemiring.toSemiring
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Semifield.toDivisionSemiring
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toSemifield
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                    (Fin.fintype n) (instDecidableEqFin n))))
              inst_3 inst_4
              (@MonoidHom.comp (@UpperTheory.V.Hi.GLw L inst inst_1 n (w j)) (@UpperTheory.V.Hi.GV L inst inst_1 n (Fin q) w)
                (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
                  (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
                  (@RingHom.id A
                    (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))))
                  M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
                (@MulOneClass.toMulOne (@UpperTheory.V.Hi.GLw L inst inst_1 n (w j))
                  (@Monoid.toMulOneClass (@UpperTheory.V.Hi.GLw L inst inst_1 n (w j))
                    (@DivInvMonoid.toMonoid (@UpperTheory.V.Hi.GLw L inst inst_1 n (w j))
                      (@Group.toDivInvMonoid (@UpperTheory.V.Hi.GLw L inst inst_1 n (w j))
                        (@Units.instGroup
                          (Matrix (Fin n) (Fin n)
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                          (@Semiring.toMonoid
                            (Matrix (Fin n) (Fin n)
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                            (@Matrix.semiring (Fin n)
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionSemiring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Semifield.toDivisionSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toSemifield
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (Fin.fintype n) (instDecidableEqFin n))))))))
                (@MulOneClass.toMulOne (@UpperTheory.V.Hi.GV L inst inst_1 n (Fin q) w)
                  (@Monoid.toMulOneClass (@UpperTheory.V.Hi.GV L inst inst_1 n (Fin q) w)
                    (@Pi.monoid (Fin q) (fun (v : Fin q) ↦ @UpperTheory.V.Hi.GLw L inst inst_1 n (w v)) fun (i : Fin q) ↦
                      @Units.instMonoid
                        (Matrix (Fin n) (Fin n)
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i)))
                        (@Semiring.toMonoid
                          (Matrix (Fin n) (Fin n)
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i)))
                          (@Matrix.semiring (Fin n)
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i))
                            (@DivisionSemiring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i))
                              (@Semifield.toDivisionSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i))
                                (@Field.toSemifield
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i)))))
                            (Fin.fintype n) (instDecidableEqFin n))))))
                (@MulOneClass.toMulOne
                  (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
                    (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
                    (@RingHom.id A
                      (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))))
                    M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
                  (@MulZeroOneClass.toMulOneClass
                    (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
                      (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
                      (@RingHom.id A
                        (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))))
                      M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
                    (@instMulZeroOneClassOfSemiring
                      (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
                        (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
                        (@RingHom.id A
                          (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))))
                        M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
                      (@Module.End.instSemiring A M (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
                        (@AddCommGroup.toAddCommMonoid M inst_3) inst_4))))
                ρ (@UpperTheory.V.Pa.atJ L inst inst_1 n q w j))
              (@UpperTheory.V.AlgebraTools.iwC
                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                  (@NumberField.instCommRingRingOfIntegers L inst)
                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                  (@NumberField.instCommRingRingOfIntegers L inst)
                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j))
                (@UniformSpace.toTopologicalSpace
                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                    (@NumberField.instCommRingRingOfIntegers L inst)
                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instUniformSpace (@NumberField.RingOfIntegers L inst)
                    (@NumberField.instCommRingRingOfIntegers L inst)
                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                (@GlobalTheory.LocalData.isLocalField L inst inst_1 (w j)) n (C j)))
            m) := by sorry
