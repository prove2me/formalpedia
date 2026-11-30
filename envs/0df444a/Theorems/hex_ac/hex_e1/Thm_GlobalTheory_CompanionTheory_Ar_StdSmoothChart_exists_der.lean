-- Prove2me | Theorems.hex_ac.hex_e1.Thm_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_exists_der
-- name    : GlobalTheory.CompanionTheory.Ar.StdSmoothChart.exists_der
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:15:38.873667+00:00
-- url     : https://prove2.me/theorems/ace108cb-fe12-462a-bfc2-9c67993fd1cb
-- title:
--   Std Smooth Chart: exists der
-- statement:
--   The Std Smooth Chart construction uses the exists der property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DerivationDeterminesChart.lean#L126-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DerivationDeterminesChart.lean#L126-L148

import Mathlib
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
import Definitions.hex_ac.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ImplicitFunctionHolomorphicStatement
import Definitions.hex_8e.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AnChart
import Definitions.hex_fa.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationDeterminesChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.StdSmoothChart
open MvPolynomial
variable {R A ι σ : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype σ]

theorem GlobalTheory.CompanionTheory.Ar.StdSmoothChart.exists_der [Fintype ι] (P : Algebra.SubmersivePresentation R A ι σ) (ψ : R →+* ℂ)
    (x v : ι → ℂ) (hx : ∀ j, eval₂ ψ x (P.relation j) = 0)
    (hv : ∀ j, dirDeriv ψ x v (P.relation j) = 0) (χ : A →+* ℂ)
    (hχ : ∀ p : MvPolynomial ι R, χ (algebraMap P.Ring A p) = eval₂ ψ x p) :
    ∃ D : A →+ ℂ, (∀ r, D (algebraMap R A r) = 0) ∧
      (∀ a b, D (a * b) = χ a * D b + χ b * D a) ∧
      ∀ p : MvPolynomial ι R, D (algebraMap P.Ring A p) = dirDeriv ψ x v p := by sorry
