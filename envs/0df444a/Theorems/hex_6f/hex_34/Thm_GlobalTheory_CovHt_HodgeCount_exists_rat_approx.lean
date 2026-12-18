-- Prove2me | Theorems.hex_6f.hex_34.Thm_GlobalTheory_CovHt_HodgeCount_exists_rat_approx
-- name    : GlobalTheory.CovHt.HodgeCount.exists_rat_approx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:30:45.553148+00:00
-- url     : https://prove2.me/theorems/6f348a24-e33e-5884-a9ca-15887793a45f
-- title:
--   Hodge Count: exists rat approx
-- statement:
--   The Hodge Count construction uses the exists rat approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticVolumeLeCount.lean#L175-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticVolumeLeCount.lean#L175-L198

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_a6.hex_a0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolGe_c283be8826040447
import Definitions.hex_77.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsRatSecOfPull
import Definitions.hex_15.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArTopOfInduced
import Definitions.hex_33.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BijectiveCompAlgebraMap
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLeOfIsAlgebraic
import Definitions.hex_a0.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistIsModelNefFib
import Definitions.hex_e4.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsElementHeightDifference
import Definitions.hex_17.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricShiftElement
import Definitions.hex_70.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPow
import Definitions.hex_88.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPullback
import Definitions.hex_54.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfInducedOfInduced
import Definitions.hex_2a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MSmoothAndSemiPosIff
import Definitions.hex_8e.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticVolumeLeCount
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support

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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions GlobalTheory.CompHt GlobalTheory.TrueGeo.IndScale
open scoped ENNReal
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.HodgeCount
variable {F : Type} [Field F] [NumberField F] {C : CxSt F} {Y : Var F} {A : Adl C Y}

theorem GlobalTheory.CovHt.HodgeCount.exists_rat_approx {c : HeightOneSpectrum (𝓞 F) → ℝ} (hc : (Function.support c).Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : HeightOneSpectrum (𝓞 F) → ℝ, (Function.support δ).Finite ∧ (∀ v, 0 ≤ δ v) ∧ ∑ᶠ v, δ v ≤ ε ∧
      ∀ v, ∃ r : ℚ, (c + -δ) v = r * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by sorry
