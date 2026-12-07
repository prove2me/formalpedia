-- Prove2me | Theorems.hex_af.hex_d2.Thm_GlobalTheory_TwOrbLevel_twOrb_level_eq_stSum
-- name    : GlobalTheory.TwOrbLevel.twOrb_level_eq_stSum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:19:45.266006+00:00
-- url     : https://prove2.me/theorems/afd270d0-3228-5bc5-89d9-77bccefa6d28
-- title:
--   Tw Orb Level: tw Orb level eq st Sum
-- statement:
--   The Tw Orb Level construction uses the tw Orb level eq st Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitalIntegralLevelFunctionInertEqLattic.lean#L33-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitalIntegralLevelFunctionInertEqLattic.lean#L33-L193

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
import Definitions.hex_e2.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemAdjoinOfMulEqOne
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralTwistedConjInvariant
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_50.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralIndicatorEqLatticeCountStatement
import Definitions.hex_85.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSpannedByGLColumnsEqIffGLintCosetStatement
import Definitions.hex_06.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGLCompletionLatticeEqColumnsStatement
import Definitions.hex_87.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSpannedByGLColumnsMulLeftMatrixEqMulStatement
import Definitions.hex_9a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormIntegralIffLatticeUnimodularStatement
import Definitions.hex_63.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceNormGramInverseEqMulMatrixStatement
import Definitions.hex_34.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparableElementBasisIntegralStatement
import Definitions.hex_72.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalCongruenceLevelIffLatticeStableStatement
import Definitions.hex_26.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerEquivNormOneTorusNonsplitStatement
import Definitions.hex_d3.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwistedConjDeltaOfUnitModNormsStatement
import Definitions.hex_95.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjIffMulNormInvAlgStatement
import Definitions.hex_cb.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyMulLeftGeneratorEqMapSymmStatement
import Definitions.hex_fd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfIntegralMatrixCharpolyRootStatement
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfPreservesFullLatticeStatement
import Definitions.hex_93.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumTwistedOrbitalIntegralsEqFinsumParametrisedStatement
import Definitions.hex_77.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalCongruenceGLConjMaxCompactIffStatement
import Definitions.hex_39.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormOfClassOfFixedUnitsEqStatement
import Definitions.hex_76.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralLevelFunctionInertEqLattic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.TwOrbLevel
open GlobalTheory.TwLat

theorem GlobalTheory.TwOrbLevel.twOrb_level_eq_stSum : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ (w : Pl E), ¬ IsSplitAt w → ∀ (K : GlobalTheory.UnitLemma.UQ) (e : K.E ≃+* w.adicCompletion E), (∀ x, e (K.c x) = cj w (e x)) → (∀ x, x ∈ (algebraMap K.O K.E).range ↔ Valued.v (e x) ≤ 1) → (∀ x, GlobalTheory.UnitLemma.val K.O x = ordL (e x)) → qV E w = K.q ^ 2 → ∀ (k : ℕ) (t : K.O), K.Small t → GlobalTheory.UnitLemma.val K.O (algebraMap K.O K.E t) = k → ∀ (m : ℕ) (Q : (w.adicCompletion E)[X]) (B : GlobalTheory.UnitLemma.InvAlg K), Q.Monic → Q.natDegree = m → Q.Separable → IsCsr w Q → Algebra.adjoin K.E {(1 + algebraMap K.O B.A t * B.g)} = ⊤ → aeval (1 + algebraMap K.O B.A t * B.g) (Q.map e.symm.toRingHom) = 0 → Module.finrank K.E B.A = Q.natDegree → (1 + algebraMap K.O B.A t * B.g) * B.σ (1 + algebraMap K.O B.A t * B.g) = 1 → stTw m w Q (fun y : GLw m w => if y ∈ GlobalTheory.LFun.KGL w m ∧ nrmL m w y ∈ {g : GLw m w | g ∈ GlobalTheory.LFun.KGL w m ∧ ∀ i j, Valued.v (g.val i j - (1 : Matrix (Fin m) (Fin m) (w.adicCompletion E)) i j) ≤ WithZero.exp (-(k : ℤ))} then 1 else 0) = ((B.stSum : ℚ) : ℂ) := by sorry
