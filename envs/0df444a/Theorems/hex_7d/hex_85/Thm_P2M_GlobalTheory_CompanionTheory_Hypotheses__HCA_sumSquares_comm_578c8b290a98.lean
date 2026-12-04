-- Prove2me | Theorems.hex_7d.hex_85.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_sumSquares_comm_578c8b290a98
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_sumSquares_comm_578c8b290a98
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:04:53.496786+00:00
-- url     : https://prove2.me/theorems/7d85e0a1-92a1-577c-b24e-98943ed1d60a
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA sum Squares comm 578c8b290a98: P2 M Global Theory Companion Theory Hypotheses  HCA sum Squares comm 578c8b290a98
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA sum Squares comm 578c8b290a98 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA sum Squares comm 578c8b290a98 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SumSquaresComm.lean#L55-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SumSquaresComm.lean#L55-L90

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_77.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DifferentiableAtOrbit
import Definitions.hex_49.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieAlgebraOfLinearGroupClosedStatement
import Definitions.hex_7a.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SmoothVectorsInvariantSubspaceStatement
import Definitions.hex_1f.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVectorStatement
import Definitions.hex_91.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionAdditiveStatement
import Definitions.hex_d1.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionConjugationStatement
import Definitions.hex_91.hex_25.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SumSquaresComm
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_sumSquares_comm_578c8b290a98 {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hG : IsLinRed G)
    (hrep : Formalism.QuantumDeterminants.IsCRepOn G π) {d : ℕ} (b : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (hb : ∀ i, b i ∈ HCSS.lieOf G) {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ G)
    (O : Matrix (Fin d) (Fin d) ℝ) (hO : Oᵀ * O = 1) (hkb : ∀ i, k * b i * k⁻¹ = ∑ l, O l i • b l)
    {v : H} (hv : IsSmoothVec G π v) :
    π k (∑ i, dRep π (b i) (dRep π (b i) v)) = ∑ i, dRep π (b i) (dRep π (b i) (π k v)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«sumSquares_comm» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_sumSquares_comm_578c8b290a98
