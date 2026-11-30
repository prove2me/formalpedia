-- Prove2me | Theorems.hex_bf.hex_5a.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_expand
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup.expand
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:50:34.131547+00:00
-- url     : https://prove2.me/theorems/bf5acb64-ed5c-5452-a343-2f126344e2b0
-- title:
--   Rel Sup: expand
-- statement:
--   The Rel Sup construction uses the expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MonomialFormInRelativeImage.lean#L228-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MonomialFormInRelativeImage.lean#L228-L252

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_24.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegMul
import Definitions.hex_83.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialMemExceptionalIdeal
import Definitions.hex_fa.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialFormInRelativeImage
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
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.LaurentD
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup
variable {K : Type} [Field K] {n d : ℕ}

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup.expand {R M X : Type} [CommRing R] [AddCommGroup M] [Module R M] {a : ℕ} (c : R) (F : X → M)
    (f : Fin a → X) (x₀ : X) (m' : Fin a → M) (hm : ∀ i, m' i = 0 ∨ m' i = F x₀)
    (Q : AddSubmonoid (⋀[R]^a M))
    (hQ : ∀ s : Finset (Fin a), c • exteriorPower.ιMulti R a (fun i => F (if i ∈ s then f i else x₀)) ∈ Q) :
    c • exteriorPower.ιMulti R a (fun i => F (f i) + m' i) ∈ Q := by sorry
