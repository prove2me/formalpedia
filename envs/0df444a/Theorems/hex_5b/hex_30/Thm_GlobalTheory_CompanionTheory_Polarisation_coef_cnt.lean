-- Prove2me | Theorems.hex_5b.hex_30.Thm_GlobalTheory_CompanionTheory_Polarisation_coef_cnt
-- name    : GlobalTheory.CompanionTheory.Polarisation.coef_cnt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:14:15.595546+00:00
-- url     : https://prove2.me/theorems/5b300bc3-8691-54eb-89bb-57fc8fe91293
-- title:
--   Polarisation: coef cnt
-- statement:
--   The Polarisation construction uses the coef cnt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPermOfCntEq.lean#L58-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPermOfCntEq.lean#L58-L63

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_5a.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPermOfCntEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Polarisation

theorem GlobalTheory.CompanionTheory.Polarisation.coef_cnt {ι : Type} {m : ℕ} (F : (Fin m → ι) → ℝ)
    (hF : ∀ (f : Fin m → ι) (σ : Equiv.Perm (Fin m)), F (f ∘ σ) = F f) (f : Fin m → ι) :
    coef F (cnt f) = F f := by sorry
