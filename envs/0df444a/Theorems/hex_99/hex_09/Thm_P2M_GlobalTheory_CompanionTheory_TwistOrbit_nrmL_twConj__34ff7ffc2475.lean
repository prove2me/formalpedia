-- Prove2me | Theorems.hex_99.hex_09.Thm_P2M_GlobalTheory_CompanionTheory_TwistOrbit_nrmL_twConj__34ff7ffc2475
-- name    : P2M_GlobalTheory_CompanionTheory_TwistOrbit_nrmL_twConj__34ff7ffc2475
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T23:11:59.912213+00:00
-- url     : https://prove2.me/theorems/9909c01d-1bb0-5773-bd71-98990156bb0c
-- title:
--   P2 M Global Theory Companion Theory Twist Orbit nrm L tw Conj  34ff7ffc2475: P2 M Global Theory Companion Theory Twist Orbit nrm L tw Conj  34ff7ffc2475
-- statement:
--   The P2 M Global Theory Companion Theory Twist Orbit nrm L tw Conj  34ff7ffc2475 construction uses the P2 M Global Theory Companion Theory Twist Orbit nrm L tw Conj  34ff7ffc2475 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalSupportFacts.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalSupportFacts.lean#L33-L42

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

theorem P2M_GlobalTheory_CompanionTheory_TwistOrbit_nrmL_twConj__34ff7ffc2475 (hU : Unr E) (n : ℕ) (w : Pl E) (x y : GLw n w) :
    nrmL n w (x⁻¹ * y * thL n w x) = x⁻¹ * nrmL n w y * x := by sorry

alias «GlobalTheory».«CompanionTheory».«TwistOrbit».«nrmL_twConj'» := P2M_GlobalTheory_CompanionTheory_TwistOrbit_nrmL_twConj__34ff7ffc2475
