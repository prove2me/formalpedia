-- Prove2me | Theorems.hex_a7.hex_69.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordDelta_dRep_real_smul_935553a35ba5
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordDelta_dRep_real_smul_935553a35ba5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:05:45.641837+00:00
-- url     : https://prove2.me/theorems/a7693266-a27f-5821-a747-6330dbafcc49
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Word Delta d Rep real smul 935553a35ba5: P2 M Global Theory Companion Theory Hypotheses  HCA Word Delta d Rep real smul 935553a35ba5
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Word Delta d Rep real smul 935553a35ba5 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Word Delta d Rep real smul 935553a35ba5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/WordBoundOfDelta.lean#L20-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/WordBoundOfDelta.lean#L20-L36

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_49.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieAlgebraOfLinearGroupClosedStatement
import Definitions.hex_7a.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SmoothVectorsInvariantSubspaceStatement
import Definitions.hex_1f.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVectorStatement
import Definitions.hex_91.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionAdditiveStatement
import Definitions.hex_32.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionCommutatorStatement
import Definitions.hex_f7.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HermitianFormLieWordGrowthStatement
import Definitions.hex_ca.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SmoothVectorHermitianFormGrowthStatement
import Definitions.hex_cd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LinearIndependentCoefficientNormBoundStatement
import Definitions.hex_de.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieBasisCoordinateGrowthBoundStatement
import Definitions.hex_1c.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_WordBoundOfDelta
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.WordDelta

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordDelta_dRep_real_smul_935553a35ba5 {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hG : IsLinRed G) (hrep : Formalism.QuantumDeterminants.IsCRepOn G π) {v : H} (hv : IsSmoothVec G π v) {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ HCSS.lieOf G) (r : ℝ) :
    dRep π (r • X) v = (r : ℂ) • dRep π X v := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«WordDelta».«dRep_real_smul» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordDelta_dRep_real_smul_935553a35ba5
