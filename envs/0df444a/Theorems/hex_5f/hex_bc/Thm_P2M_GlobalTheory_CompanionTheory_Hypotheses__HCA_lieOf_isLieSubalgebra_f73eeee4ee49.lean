-- Prove2me | Theorems.hex_5f.hex_bc.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_lieOf_isLieSubalgebra_f73eeee4ee49
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_lieOf_isLieSubalgebra_f73eeee4ee49
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:33:35.464295+00:00
-- url     : https://prove2.me/theorems/5fbc1d86-9ee5-5d7e-9b78-df18ab0f13dc
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA lie Of is Lie Subalgebra f73eeee4ee49: P2 M Global Theory Companion Theory Hypotheses  HCA lie Of is Lie Subalgebra f73eeee4ee49
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA lie Of is Lie Subalgebra f73eeee4ee49 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA lie Of is Lie Subalgebra f73eeee4ee49 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LieAlgebraOfLinearGroupClosed.lean#L10-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LieAlgebraOfLinearGroupClosed.lean#L10-L22

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_f1.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieAlgebraOfExpLocal
import Definitions.hex_5d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicStabilizerBlockUnit
import Definitions.hex_d6.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieAlgebraOfLinearGroupClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_lieOf_isLieSubalgebra_f73eeee4ee49 : ∀ {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} (hG : IsLinRed G),
    (∀ X Y, X ∈ HCSS.lieOf G → Y ∈ HCSS.lieOf G → X + Y ∈ HCSS.lieOf G) ∧
    (∀ (r : ℝ) X, X ∈ HCSS.lieOf G → r • X ∈ HCSS.lieOf G) ∧
    (∀ X Y, X ∈ HCSS.lieOf G → Y ∈ HCSS.lieOf G → X * Y - Y * X ∈ HCSS.lieOf G) ∧
    (∀ k ∈ G, ∀ X ∈ HCSS.lieOf G, k * X * k⁻¹ ∈ HCSS.lieOf G) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«lieOf_isLieSubalgebra» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_lieOf_isLieSubalgebra_f73eeee4ee49
