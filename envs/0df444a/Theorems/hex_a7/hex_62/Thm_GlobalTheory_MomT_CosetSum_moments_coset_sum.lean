-- Prove2me | Theorems.hex_a7.hex_62.Thm_GlobalTheory_MomT_CosetSum_moments_coset_sum
-- name    : GlobalTheory.MomT.CosetSum.moments_coset_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:34:28.245839+00:00
-- url     : https://prove2.me/theorems/a762f887-d800-5af2-bf2e-baa3da10d6d7
-- title:
--   Coset Sum: moments coset sum
-- statement:
--   The Coset Sum construction uses the moments coset sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MomentsCosetSum.lean#L363-L491
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MomentsCosetSum.lean#L363-L491

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_35.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDualStatement
import Definitions.hex_d8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexEqOfSelfDualAlternatingStatement
import Definitions.hex_67.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRationalStatement
import Definitions.hex_3f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodLatticeHalfLatticeInclusionsSplitPrimeStatement
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_d0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLiftHalfLatticeRationalStatement
import Definitions.hex_74.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFactsStatement
import Definitions.hex_7c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSumStatement
import Definitions.hex_63.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShapeStatement
import Definitions.hex_f2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentsTranslateRationalPointUnitDenominatorStatement
import Definitions.hex_5a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentsCosetSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.CosetSum

theorem GlobalTheory.MomT.CosetSum.moments_coset_sum : ∀ (X : Fields) (A : Amb X) (a b : ℕ) (S SG : Finset (HeightOneSpectrum (𝓞 X.E))) (ϖ : 𝓞 X.E) (p g cA : ℕ) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)) (N'' : Submodule (𝓞 X.E) (Sp X.E b)) [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) (ι : X.K →+* ℂ_[p]) (un : X.Tau → ℂ_[p]) (κ : ℂ) (F : ℕ), Ctx A a b S SG ϖ p g cA → IsSdLat N → IsSdLat N' → IsSdLat N'' → (∀ y ∈ N', (ϖ : X.E) • y ∈ N'') → (∀ y ∈ N'', star (ϖ : X.E) • y ∈ N') → PtMom A a b lam ι un (star (ϖ : X.E) / (ϖ : X.E)) → κ ∈ TaylorLogMetric.Qbar → ‖TaylorLogMetric.lamC lam κ‖ ^ 2 ≤ (p : ℝ) ^ F → (per A N N'').toAddSubgroup.relIndex (per A N N').toAddSubgroup ∣ p ^ F → (∀ R : Finset (HomE X.E a b), IsReps (per A N N').toAddSubgroup (per A N N'').toAddSubgroup R → ∀ z, ∑ y ∈ R, Wx A y (A.e a b N N') z = ((Real.sqrt (R.card : ℝ) : ℝ) : ℂ) * κ * A.e a b N N'' z) → ∀ J : Finset (HomE X.E a b), IsReps (mulLat (p * g) (homAt S N N')).toAddSubgroup (smulLat (((cA * g : ℕ) : X.E) * star (ϖ : X.E)) (per A N N' ⊓ per A N N'')).toAddSubgroup J → ∀ x ∈ divLat cA (homAt S N N'), x ∈ homAt (divs ϖ) N N' → InIntClosure (per A N N'' : Set (HomE X.E a b)) (fun t m => ((p : ℂ_[p]) ^ F)⁻¹ * ptTab ι un t m) Set.univ fun m => TaylorLogMetric.lamC lam (∑ j ∈ J, jetC A.cD (A.thInd S N N' (p * g) (x + j)) m) := by sorry
