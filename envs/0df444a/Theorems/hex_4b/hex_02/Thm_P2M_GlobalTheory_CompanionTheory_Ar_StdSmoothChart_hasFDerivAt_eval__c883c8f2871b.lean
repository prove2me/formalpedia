-- Prove2me | Theorems.hex_4b.hex_02.Thm_P2M_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_hasFDerivAt_eval__c883c8f2871b
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_hasFDerivAt_eval__c883c8f2871b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:30:38.243878+00:00
-- url     : https://prove2.me/theorems/4b022921-8e8f-46d0-9497-eee0fb23f235
-- title:
--   P2 M Global Theory Companion Theory Ar Std Smooth Chart has FDeriv At eval  c883c8f2871b: P2 M Global Theory Companion Theory Ar Std Smooth Chart has FDeriv At eval  c883c8f2871b
-- statement:
--   The P2 M Global Theory Companion Theory Ar Std Smooth Chart has FDeriv At eval  c883c8f2871b construction uses the P2 M Global Theory Companion Theory Ar Std Smooth Chart has FDeriv At eval  c883c8f2871b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DerivationDeterminesChart.lean#L52-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DerivationDeterminesChart.lean#L52-L59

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
variable {R ι : Type} [CommRing R]

theorem P2M_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_hasFDerivAt_eval__c883c8f2871b [Fintype ι] [DecidableEq ι] (ψ : R →+* ℂ) (p : MvPolynomial ι R)
    (x : ι → ℂ) :
    HasFDerivAt (fun x => eval₂ ψ x p)
      (∑ i, eval₂ ψ x (pderiv i p) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i)
      x := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«StdSmoothChart».«hasFDerivAt_eval₂» := P2M_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_hasFDerivAt_eval__c883c8f2871b
