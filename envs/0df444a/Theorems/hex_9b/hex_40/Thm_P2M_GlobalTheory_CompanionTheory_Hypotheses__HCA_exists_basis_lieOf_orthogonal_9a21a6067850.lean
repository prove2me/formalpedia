-- Prove2me | Theorems.hex_9b.hex_40.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_exists_basis_lieOf_orthogonal_9a21a6067850
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_exists_basis_lieOf_orthogonal_9a21a6067850
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:06:01.650199+00:00
-- url     : https://prove2.me/theorems/9b409c92-b80a-5875-bf38-1d8e5eedffe8
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA exists basis lie Of orthogonal 9a21a6067850: P2 M Global Theory Companion Theory Hypotheses  HCA exists basis lie Of orthogonal 9a21a6067850
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA exists basis lie Of orthogonal 9a21a6067850 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA exists basis lie Of orthogonal 9a21a6067850 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsBasisLieOfOrthogonal.lean#L71-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsBasisLieOfOrthogonal.lean#L71-L113

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_d6.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieAlgebraOfLinearGroupClosed
import Definitions.hex_5b.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsBasisLieOfOrthogonal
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
open GlobalTheory.CompanionTheory.Hypotheses₂.HCA.InvBasis

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_exists_basis_lieOf_orthogonal_9a21a6067850 : ∀ {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} (_hG : IsLinRed G), ∃ (d : ℕ) (b : Fin d → Matrix (Fin n) (Fin n) ℂ), (∀ i, b i ∈ HCSS.lieOf G) ∧ LinearIndependent ℝ b ∧ (∀ X ∈ HCSS.lieOf G, ∃ r : Fin d → ℝ, X = ∑ i, r i • b i) ∧ ∀ k ∈ maxCpt G, ∃ O : Matrix (Fin d) (Fin d) ℝ, Oᵀ * O = 1 ∧ ∀ i, k * b i * k⁻¹ = ∑ l, O l i • b l := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«exists_basis_lieOf_orthogonal» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_exists_basis_lieOf_orthogonal_9a21a6067850
