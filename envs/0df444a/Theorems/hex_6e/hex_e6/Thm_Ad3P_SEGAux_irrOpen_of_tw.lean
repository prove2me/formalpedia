-- Prove2me | Theorems.hex_6e.hex_e6.Thm_Ad3P_SEGAux_irrOpen_of_tw
-- name    : Ad3P.SEGAux.irrOpen_of_tw
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T19:28:32.116084+00:00
-- url     : https://prove2.me/theorems/6ee688cb-bad4-5b23-8c29-8698651560b1
-- title:
--   SEGAux: irr Open of tw
-- statement:
--   The SEGAux construction uses the irr Open of tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/CyclicCharacterEigen/FrobeniusEigenvaluesTraceZeroAdjoint.lean#L32-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/CyclicCharacterEigen/FrobeniusEigenvaluesTraceZeroAdjoint.lean#L32-L43

import Definitions.hex_67.hex_96.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_CyclicCharacterEigen_PropEG
import Definitions.hex_1f.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ClosedHeckeCosets_IsClosedSmall
import Definitions.hex_17.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_SelfTwGal
import Definitions.hex_02.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_Ad0IrrMulVec
import Definitions.hex_32.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_QuadraticCharpolyCoeffDifference
import Definitions.hex_ef.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FrobeniusEigenvaluesTwist
import Definitions.hex_e9.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_SchurTwistHolds
import Definitions.hex_b5.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_GaloisRepIrreducibilityCriterion
import Definitions.hex_16.hex_df.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_CyclicCharacterEigen_FrobeniusEigenvaluesTraceZeroAdjoint
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Polynomial GlobalTheory.CuspRep GlobalTheory.HeckeGal
open GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Bc UpperTheory.V.Base UpperTheory.V.Published UpperTheory.V.Sd UpperTheory.V.Sd.EG
open Ad3P Ad3P.SEGAux

theorem Ad3P.SEGAux.irrOpen_of_tw {l : ℕ} [Fact l.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ] (r : Γ →* GL (Fin 2) (Qbar l))
    (D : Γ →* (Qbar l)ˣ) (h : IrrOpen (tw r D)) : IrrOpen r := by sorry
