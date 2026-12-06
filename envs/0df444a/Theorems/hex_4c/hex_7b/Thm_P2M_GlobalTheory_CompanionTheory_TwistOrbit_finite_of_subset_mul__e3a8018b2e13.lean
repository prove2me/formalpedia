-- Prove2me | Theorems.hex_4c.hex_7b.Thm_P2M_GlobalTheory_CompanionTheory_TwistOrbit_finite_of_subset_mul__e3a8018b2e13
-- name    : P2M_GlobalTheory_CompanionTheory_TwistOrbit_finite_of_subset_mul__e3a8018b2e13
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T22:45:03.425566+00:00
-- url     : https://prove2.me/theorems/4c7b2386-38e7-5d2f-9a52-69261dec4783
-- title:
--   P2 M Global Theory Companion Theory Twist Orbit finite of subset mul  e3a8018b2e13: P2 M Global Theory Companion Theory Twist Orbit finite of subset mul  e3a8018b2e13
-- statement:
--   The P2 M Global Theory Companion Theory Twist Orbit finite of subset mul  e3a8018b2e13 construction uses the P2 M Global Theory Companion Theory Twist Orbit finite of subset mul  e3a8018b2e13 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalSupportFacts.lean#L15-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalSupportFacts.lean#L15-L29

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_98.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousInvolutiveLocalTransposeInverse
import Definitions.hex_3a.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitCompactModCentralizerSeparableLocalStatement
import Definitions.hex_b7.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormCommutingTwistedConjCompactMemTwistedCentral
import Definitions.hex_76.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSupportFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.G8
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwistOrbit

theorem P2M_GlobalTheory_CompanionTheory_TwistOrbit_finite_of_subset_mul__e3a8018b2e13 {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (T K' : Subgroup G)
    (hK' : IsOpen (K' : Set G)) (D : Set G) (hD : IsCompact D)
    (P : G → Prop) (hP : ∀ x, P x → ∃ t ∈ T, ∃ d ∈ D, x = t * d) :
    {q : DoubleCoset.Quotient (T : Set G) (K' : Set G) | P (Quotient.out q)}.Finite := by sorry

alias «GlobalTheory».«CompanionTheory».«TwistOrbit».«finite_of_subset_mul'» := P2M_GlobalTheory_CompanionTheory_TwistOrbit_finite_of_subset_mul__e3a8018b2e13
