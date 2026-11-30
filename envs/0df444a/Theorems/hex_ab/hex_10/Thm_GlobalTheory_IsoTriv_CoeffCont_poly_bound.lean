-- Prove2me | Theorems.hex_ab.hex_10.Thm_GlobalTheory_IsoTriv_CoeffCont_poly_bound
-- name    : GlobalTheory.IsoTriv.CoeffCont.poly_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:25:42.83118+00:00
-- url     : https://prove2.me/theorems/ab10fb2e-9783-51c7-b2ad-28e3db63ca83
-- title:
--   Coeff Cont: poly bound
-- statement:
--   The Coeff Cont construction uses the poly bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeriesCoeffUniformlyContinuousInCoeffsProof.lean#L16-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeriesCoeffUniformlyContinuousInCoeffsProof.lean#L16-L66

import Mathlib
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_5a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeriesCoeffUniformlyContinuousInCoeffsProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IsoTriv GlobalTheory.IsoTriv.CoeffCont
open MvPowerSeries

theorem GlobalTheory.IsoTriv.CoeffCont.poly_bound {C : Type} [Field C] (v : AddValuation C (WithTop ℝ)) {κ : Type} (Q : MvPolynomial κ C) :
    ∃ K : ℝ, ∀ (N : ℝ) (s s' : κ → C), (∀ k, (0 : WithTop ℝ) ≤ v (s k)) → (∀ k, (0 : WithTop ℝ) ≤ v (s' k)) →
      (∀ k, ((N : ℝ) : WithTop ℝ) ≤ v (s k - s' k)) →
      ((N - K : ℝ) : WithTop ℝ) ≤ v (MvPolynomial.eval s Q - MvPolynomial.eval s' Q) ∧
      ((-K : ℝ) : WithTop ℝ) ≤ v (MvPolynomial.eval s Q) := by sorry
