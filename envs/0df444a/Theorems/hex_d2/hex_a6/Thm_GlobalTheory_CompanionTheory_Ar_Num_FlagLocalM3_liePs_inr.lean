-- Prove2me | Theorems.hex_d2.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_Num_FlagLocalM3_liePs_inr
-- name    : GlobalTheory.CompanionTheory.Ar.Num.FlagLocalM3.liePs_inr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:26:57.963511+00:00
-- url     : https://prove2.me/theorems/d2a69272-ae4d-5113-8d7d-ef7115044cae
-- title:
--   Flag Local M3: lie Ps inr
-- statement:
--   The Flag Local M3 construction uses the lie Ps inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FlagM3FromLocal.lean#L57-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FlagM3FromLocal.lean#L57-L63

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_f7.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalPairSplitSumStatement
import Definitions.hex_74.hex_02.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycNumIntAndComb
import Definitions.hex_8b.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycleNumberLinearStatement
import Definitions.hex_52.hex_48.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_DivisorCycleSubstitutionStatement
import Definitions.hex_6c.hex_47.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycleNumberRenameStatement
import Definitions.hex_7f.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagM3FromLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FlagLocalM3
noncomputable section
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ]

theorem GlobalTheory.CompanionTheory.Ar.Num.FlagLocalM3.liePs_inr (j j' m : ℕ) (τ : Ψ) :
    (liePs (N := j + j') j m (Sum.inr τ) : MvPolynomial (Ψ × Fin (j + j')) ℝ) =
      rename (fun i : Fin j' => (τ, Fin.natAdd j i))
        (∑ i : Fin j', (-(X i : MvPolynomial (Fin j') ℝ)) ^ m) := by sorry
