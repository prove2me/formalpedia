-- Prove2me | Theorems.hex_5d.hex_4a.Thm_GlobalTheory_Poinc_Sep_ExactSums_sumI_fourier
-- name    : GlobalTheory.Poinc.Sep.ExactSums.sumI_fourier
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T03:38:30.748649+00:00
-- url     : https://prove2.me/theorems/5d4a1740-b03a-5d65-94b9-f15dc001b10f
-- title:
--   Exact Sums: sum I fourier
-- statement:
--   The Exact Sums construction uses the sum I fourier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSystemClassSumsValuesOfFunctions.lean#L22-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSystemClassSumsValuesOfFunctions.lean#L22-L78

import Mathlib
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_d3.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveLabelHomLatticeModLevelThetaMemberStatement
import Definitions.hex_d3.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividingThetaConstantsGenerateIntegralTorsionLabStatement
import Definitions.hex_50.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsTorusTranslatesTwistedSumsStatement
import Definitions.hex_82.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SumFCalculus
import Definitions.hex_50.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsUnitTermZero
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
import Definitions.hex_64.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSystemClassSumsValuesOfFunctions
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.ExactSums

theorem GlobalTheory.Poinc.Sep.ExactSums.sumI_fourier {V : Type} [CommRing V] [IsDomain V] (I : Ideal V) {n : ℕ} [NeZero n] {ω : V}
    (hω : IsPrimitiveRoot ω n) {G : Type} [AddCommGroup G] [Fintype G] (d : V) (hd : d * (Fintype.card G : V) = 1)
    {Ix : Type} (w : Ix → G → ZMod n) (hw : ∀ mu τ τ', w mu (τ + τ') = w mu τ + w mu τ') (κ : Ix)
    (x : Ix → V) (s : G → V) (h : ∀ τ, SumI I (fun mu => ω ^ (w mu τ).val * x mu) (s τ))
    (f : Ix → V) (hf1 : ∀ mu, (∀ τ, w mu τ = w κ τ) → f mu = x mu)
    (hf0 : ∀ mu, ¬ (∀ τ, w mu τ = w κ τ) → f mu = 0) :
    SumI I f (d * ∑ τ, ω ^ (-(w κ τ)).val * s τ) := by sorry
