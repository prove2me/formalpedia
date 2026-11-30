-- Prove2me | Theorems.hex_5a.hex_58.Thm_GlobalTheory_CompanionTheory_CTFin_Slice1_coeff_comp
-- name    : GlobalTheory.CompanionTheory.CTFin.Slice1.coeff_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:17:56.343135+00:00
-- url     : https://prove2.me/theorems/5a587e10-252a-5e6a-b98d-e1898b04d98c
-- title:
--   Slice1: coeff comp
-- statement:
--   The Slice1 construction uses the coeff comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommuteRtOfMemZalg.lean#L212-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommuteRtOfMemZalg.lean#L212-L221

import Mathlib
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_1f.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimCoefficientsFiniteDetermining
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.Slice1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CompanionTheory.CTFin.Slice1.coeff_comp {K K' W : Type} [Group K] [Group K'] [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ K' W)
    (f : K →* K') (κ : K') {c : K' → ℂ} (hc : c ∈ GlobalTheory.Published.AutFin.coeffSpan ρ) :
    (fun k => c (f k * κ)) ∈ GlobalTheory.Published.AutFin.coeffSpan (ρ.comp f) := by sorry
