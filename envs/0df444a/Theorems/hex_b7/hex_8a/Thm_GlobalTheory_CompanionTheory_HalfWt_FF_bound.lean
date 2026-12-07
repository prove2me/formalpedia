-- Prove2me | Theorems.hex_b7.hex_8a.Thm_GlobalTheory_CompanionTheory_HalfWt_FF_bound
-- name    : GlobalTheory.CompanionTheory.HalfWt.FF_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:14.47472+00:00
-- url     : https://prove2.me/theorems/b78a5fe5-63c9-5a43-8afd-8d1257e55391
-- title:
--   Half Wt: FF bound
-- statement:
--   The Half Wt construction uses the FF bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StripTransport.lean#L93-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StripTransport.lean#L93-L181

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_a1.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StripTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open MeasureTheory Complex Set
open scoped ComplexConjugate Real
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWt

theorem GlobalTheory.CompanionTheory.HalfWt.FF_bound (hB1 : B1) (hB2 : B2) (k N M ν : ℕ) [NeZero N] [NeZero M] (hM : 2 ≤ M) (χ : DirichletCharacter ℂ N)
    (f : CuspForm (CongruenceSubgroup.Gamma1 N) (k : ℤ)) (a : ℕ → ℂ) (hf : IsForm k N χ f a)
    (ψ : DirichletCharacter ℂ M) (hν : ν ≤ 1) (s : ℂ) (hs : 2 < s.re) :
    Continuous (FF f ψ k ν s) ∧ ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧
      ∀ z : ℍ, ‖FF f ψ k ν s z‖ * (z.im⁻¹) ^ 2 ≤ g z.im := by sorry
