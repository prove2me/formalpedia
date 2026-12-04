-- Prove2me | Theorems.hex_60.hex_c4.Thm_GlobalTheory_CompanionTheory_GunrNuBound_exists_form_unit
-- name    : GlobalTheory.CompanionTheory.GunrNuBound.exists_form_unit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:11:45.774421+00:00
-- url     : https://prove2.me/theorems/60c40bba-c93e-5c08-a306-36d690d879c5
-- title:
--   Gunr Nu Bound: exists form unit
-- statement:
--   The Gunr Nu Bound construction uses the exists form unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiplicityBoundUnramified.lean#L66-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiplicityBoundUnramified.lean#L66-L92

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_48.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardHermitianMatricesModPow
import Definitions.hex_58.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicityBoundUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.PfSWUS.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GunrNuBound
variable {R : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.GunrNuBound.exists_form_unit {σ : R →+* R} {ϖ : R} {q : ℕ} {ε : ℤ} (h : IsUnrQuad R σ ϖ q ε) {n : ℕ}
    {H : Matrix (Fin n) (Fin n) R} (hH : cT σ H = H) (hnd : ¬ ∀ a b, ϖ ∣ H a b) :
    ∃ w : Fin n → R, IsUnit (bf σ H w w) := by sorry
