-- Prove2me | Theorems.hex_82.hex_bc.Thm_GlobalTheory_CompanionTheory_GunrNuBound_not_dvd_of_not_lvl
-- name    : GlobalTheory.CompanionTheory.GunrNuBound.not_dvd_of_not_lvl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:12:56.622217+00:00
-- url     : https://prove2.me/theorems/82bcbacc-f92c-5466-9501-58c8be65e7d6
-- title:
--   Gunr Nu Bound: not dvd of not lvl
-- statement:
--   The Gunr Nu Bound construction uses the not dvd of not lvl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiplicityBoundUnramified.lean#L185-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiplicityBoundUnramified.lean#L185-L209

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

theorem GlobalTheory.CompanionTheory.GunrNuBound.not_dvd_of_not_lvl {σ : R →+* R} {ϖ : R} {q : ℕ} {ε : ℤ} (h : IsUnrQuad R σ ϖ q ε) {n j k : ℕ}
    (hj : 0 < j) (hjk : j ≤ k) {H : Matrix (Fin n) (Fin n) R} (hH : cT σ H = H)
    {B : Matrix (Fin n) (Fin n) (R ⧸ lev ϖ k)} (hB : B = red ϖ k (ϖ ^ (k - j) • H))
    (hn : B ∉ lvl σ ϖ n k (j - 1)) : ¬ ∀ a b, ϖ ∣ H a b := by sorry
