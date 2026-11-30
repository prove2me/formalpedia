-- Prove2me | Theorems.hex_ce.hex_4d.Thm_GlobalTheory_MatDeriv_fderiv_entry_conj
-- name    : GlobalTheory.MatDeriv.fderiv_entry_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:01:33.34221+00:00
-- url     : https://prove2.me/theorems/ce4d2856-bd02-5091-9e62-820819119f27
-- title:
--   Mat Deriv: fderiv entry conj
-- statement:
--   The Mat Deriv construction uses the fderiv entry conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianDerivWirtingerDecomposition.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianDerivWirtingerDecomposition.lean#L8-L19

import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_5c.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianDerivWirtingerDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.MatDeriv
open scoped Topology
open GlobalTheory GlobalTheory.MatDeriv

theorem GlobalTheory.MatDeriv.fderiv_entry_conj {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ}
    (H : E → Matrix (Fin m) (Fin m) ℂ) (w : E)
    (hH : ∀ᶠ w' in 𝓝 w, (H w').IsHermitian) (a b : Fin m)
    (hd : DifferentiableAt ℝ (fun w' => H w' b a) w) (ξ : E) :
    fderiv ℝ (fun w' => H w' a b) w ξ = (starRingEnd ℂ) (fderiv ℝ (fun w' => H w' b a) w ξ) := by sorry
