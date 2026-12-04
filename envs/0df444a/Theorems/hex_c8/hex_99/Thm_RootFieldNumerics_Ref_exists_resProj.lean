-- Prove2me | Theorems.hex_c8.hex_99.Thm_RootFieldNumerics_Ref_exists_resProj
-- name    : RootFieldNumerics.Ref.exists_resProj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:16:37.730602+00:00
-- url     : https://prove2.me/theorems/c899402c-05d7-5429-809e-bf84c919e891
-- title:
--   Ref: exists res Proj
-- statement:
--   The Ref construction uses the exists res Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/SamePotTransRsmul.lean#L224-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/SamePotTransRsmul.lean#L224-L255

import Mathlib
import Definitions.hex_a4.hex_32.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogResolutionPotentialPullback
import Definitions.hex_a2.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogResolutionReindexed
import Definitions.hex_ad.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyReindexed
import Definitions.hex_ec.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFunctorialHolomorphicStatement
import Definitions.hex_3c.hex_3e.Def_Development_WeilBound_CoreStatements_FlagImmersions_SamePotTransRsmul
import Theorems.hex_cc.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_lift_a77fb64b07a2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.Ref
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar.Chg
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm blockFnField)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
variable {K₀ K : Type} [Fintype K₀] [Fintype K] {ι₀ : K₀ → Type} {ι : K → Type} [∀ k, Fintype (ι₀ k)]
  [∀ k, Fintype (ι k)] {κ : K₀ → K} {v : (Σ k, ι₀ k) → Σ k, ι k} {D : ℕ} {σ : Type} {S : PB.AnSys D σ}
  {P₀ : Ideal (MRing ι₀)} {P J : Ideal (MRing ι)}

theorem RootFieldNumerics.Ref.exists_resProj {J₀ : Ideal (MRing ι₀)} (hJ : J₀ = ⊤) (R₀ : AnLogRes P₀ J₀ D) (R : AnLogRes P J D)
    (hv : IsBlockMap κ v) (hP : P₀ ≤ imageZ v P) :
    ∃ h : R.X → R₀.X, HoloMap R.A R₀.A h ∧ ∀ x, SameOrbit (R₀.lift (h x) (h x)) (fun p => R.lift x x (v p)) := by sorry
