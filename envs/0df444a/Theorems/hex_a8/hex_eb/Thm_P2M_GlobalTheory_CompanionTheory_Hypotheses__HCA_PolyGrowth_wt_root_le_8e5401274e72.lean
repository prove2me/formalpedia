-- Prove2me | Theorems.hex_a8.hex_eb.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_wt_root_le_8e5401274e72
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_wt_root_le_8e5401274e72
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:03:49.836114+00:00
-- url     : https://prove2.me/theorems/a8eb72b9-142d-599e-9753-8bd91e87c572
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth wt root le 8e5401274e72: P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth wt root le 8e5401274e72
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth wt root le 8e5401274e72 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth wt root le 8e5401274e72 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L149-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L149-L168

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_de.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PosDefConjTransposeMulSelfEqExpPolynomial
import Definitions.hex_4a.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PolyGrowthOfIsometricOnK
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.PolyGrowth
variable {n : ℕ} {ε : Fin n → Bool}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_wt_root_le_8e5401274e72 {g L : Matrix (Fin n) (Fin n) ℂ} (hL : L.IsHermitian) (he : NormedSpace.exp L = gᴴ * g) {m : ℕ}
    (hm : 0 < m) (hw : 0 < wt g) (hlog : Real.log (wt g) ≤ m) :
    wt (NormedSpace.exp ((1 / (2 * (m : ℝ))) • L)) ≤ n * Real.exp 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«PolyGrowth».«wt_root_le» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_wt_root_le_8e5401274e72
