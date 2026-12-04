-- Prove2me | Theorems.hex_96.hex_bd.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_norm_chain_sub_partial_le_46f2bbb67ac0
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_norm_chain_sub_partial_le_46f2bbb67ac0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:04:39.438487+00:00
-- url     : https://prove2.me/theorems/96bdef3b-1ab6-5e01-b49f-5822e8677b20
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA norm chain sub partial le 46f2bbb67ac0: P2 M Global Theory Companion Theory Hypotheses  HCA norm chain sub partial le 46f2bbb67ac0
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA norm chain sub partial le 46f2bbb67ac0 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA norm chain sub partial le 46f2bbb67ac0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AnalyticVectorExponentialSeries.lean#L43-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AnalyticVectorExponentialSeries.lean#L43-L70

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_15.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVector
import Definitions.hex_49.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AnalyticVectorExponentialSeries
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_norm_chain_sub_partial_le_46f2bbb67ac0 {f : ℕ → ℝ → E} (hf : ∀ m s, HasDerivAt (f m) (f (m + 1) s) s) (N : ℕ) {A : ℝ}
    (hA : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖f (N + 1) s‖ ≤ A) :
    ‖f 0 1 - ∑ m ∈ Finset.range (N + 1), ((m.factorial : ℝ)⁻¹) • f m 0‖ ≤ A / ((N + 1).factorial : ℝ) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«norm_chain_sub_partial_le» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_norm_chain_sub_partial_le_46f2bbb67ac0
