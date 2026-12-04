-- Prove2me | Theorems.hex_5b.hex_0e.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_hasDerivAt_entry_e41d16579d15
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_hasDerivAt_entry_e41d16579d15
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:05:55.000259+00:00
-- url     : https://prove2.me/theorems/5b0e9b34-3ce0-5aeb-b289-dc1191021634
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Bracket has Deriv At entry e41d16579d15: P2 M Global Theory Companion Theory Hypotheses  HCA Bracket has Deriv At entry e41d16579d15
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Bracket has Deriv At entry e41d16579d15 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Bracket has Deriv At entry e41d16579d15 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionCommutator.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionCommutator.lean#L28-L34

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_49.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieAlgebraOfLinearGroupClosedStatement
import Definitions.hex_ee.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionCommutator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Bracket
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
open scoped Matrix.Norms.Operator

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_hasDerivAt_entry_e41d16579d15 (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • X)) i j) (X i j) 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Bracket».«hasDerivAt_entry» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_hasDerivAt_entry_e41d16579d15
