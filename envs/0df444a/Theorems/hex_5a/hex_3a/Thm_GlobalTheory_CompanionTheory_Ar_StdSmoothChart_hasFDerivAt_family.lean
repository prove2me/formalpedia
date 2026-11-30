-- Prove2me | Theorems.hex_5a.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_hasFDerivAt_family
-- name    : GlobalTheory.CompanionTheory.Ar.StdSmoothChart.hasFDerivAt_family
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:25:06.017553+00:00
-- url     : https://prove2.me/theorems/5a3a70be-b2c0-551f-bf42-2c8eed93c890
-- title:
--   Std Smooth Chart: has FDeriv At family
-- statement:
--   The Std Smooth Chart construction uses the has FDeriv At family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DerivationDeterminesChart.lean#L192-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DerivationDeterminesChart.lean#L192-L199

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.StdSmoothChart
open MvPolynomial
variable {R A ι σ : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype σ]

theorem GlobalTheory.CompanionTheory.Ar.StdSmoothChart.hasFDerivAt_family [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] (ψ : R →+* ℂ)
    (Q : J → MvPolynomial ι R) (x : ι → ℂ) :
    ∃ F : (ι → ℂ) →L[ℂ] (J → ℂ), HasFDerivAt (fun x j => eval₂ ψ x (Q j)) F x ∧
      ∀ v j, F v j = dirDeriv ψ x v (Q j) := by sorry
