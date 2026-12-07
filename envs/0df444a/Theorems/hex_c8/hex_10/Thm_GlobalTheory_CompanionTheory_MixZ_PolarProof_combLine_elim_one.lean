-- Prove2me | Theorems.hex_c8.hex_10.Thm_GlobalTheory_CompanionTheory_MixZ_PolarProof_combLine_elim_one
-- name    : GlobalTheory.CompanionTheory.MixZ.PolarProof.combLine_elim_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:20:56.47307+00:00
-- url     : https://prove2.me/theorems/c8104e65-2511-52ac-9f59-c25de2818748
-- title:
--   Polar Proof: comb Line elim one
-- statement:
--   The Polar Proof construction uses the comb Line elim one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MixedPolarizationIdentity.lean#L134-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MixedPolarizationIdentity.lean#L134-L145

import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_a0.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedPolarizationIdentity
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.ArInt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ GlobalTheory.CompanionTheory.MixZ.PolarProof
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.MixZ.PolarProof.combLine_elim_one {κ : Type} [Fintype κ] (A₀ : HermLine ι) (A : κ → HermLine ι)
    (c₀ : ∀ z, (¬ ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) → A₀.h z = 0) :
    combLine (fun o : Option κ => o.elim A₀ A) (fun o => o.elim 1 fun _ => 0) = A₀ := by sorry
