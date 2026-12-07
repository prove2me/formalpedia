-- Prove2me | Theorems.hex_58.hex_ab.Thm_P2M_GlobalTheory_CompanionTheory_TwistOrbit_continuous_nrmL__f0ca6244d20d
-- name    : P2M_GlobalTheory_CompanionTheory_TwistOrbit_continuous_nrmL__f0ca6244d20d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:32:50.350407+00:00
-- url     : https://prove2.me/theorems/58abc6cf-2658-590b-a4b9-04eece2e65e0
-- title:
--   P2 M Global Theory Companion Theory Twist Orbit continuous nrm L  f0ca6244d20d: P2 M Global Theory Companion Theory Twist Orbit continuous nrm L  f0ca6244d20d
-- statement:
--   The P2 M Global Theory Companion Theory Twist Orbit continuous nrm L  f0ca6244d20d construction uses the P2 M Global Theory Companion Theory Twist Orbit continuous nrm L  f0ca6244d20d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalSupportFacts.lean#L44-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalSupportFacts.lean#L44-L52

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem P2M_GlobalTheory_CompanionTheory_TwistOrbit_continuous_nrmL__f0ca6244d20d (hU : Unr E) (n : ℕ) (w : Pl E) : Continuous (nrmL n w) := by sorry

alias «GlobalTheory».«CompanionTheory».«TwistOrbit».«continuous_nrmL'» := P2M_GlobalTheory_CompanionTheory_TwistOrbit_continuous_nrmL__f0ca6244d20d
