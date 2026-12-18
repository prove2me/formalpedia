-- Prove2me | Theorems.hex_85.hex_c9.Thm_GlobalTheory_ArDegIndep_CurvOther_transfer_gen
-- name    : GlobalTheory.ArDegIndep.CurvOther.transfer_gen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T01:19:10.010662+00:00
-- url     : https://prove2.me/theorems/85c96046-f823-5b7a-9579-73faf6bcceeb
-- title:
--   Curv Other: transfer gen
-- statement:
--   The Curv Other construction uses the transfer gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincarePotentialPshLimit.lean#L347-L383
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincarePotentialPshLimit.lean#L347-L383

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_e4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChgEqChgWith
import Definitions.hex_ce.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPlurisubharmonicCorrectionStatement
import Definitions.hex_d0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialSmooth
import Definitions.hex_62.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjInvGradedReferenceLines
import Definitions.hex_5f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSetupCore
import Definitions.hex_33.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncComponentsLocalSnc
import Definitions.hex_a2.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfMetWeightEqPotentialHolo
import Definitions.hex_f8.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviAtLinearCombinationPotential
import Definitions.hex_d3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincarePotentialPshLimit
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_89.hex_9d.Thm_GlobalTheory_ConjugateMultiplicity_target
import Theorems.hex_9f.hex_05.Thm_GlobalTheory_DivisibleUnits_target
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_cd.hex_43.Thm_GlobalTheory_NatMulMemUnitaryExistence_target
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagPoly GlobalTheory.FlagAr Filter Topology
open GlobalTheory.ArDegIndep
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArDegIndep GlobalTheory.ArDegIndep.CurvOther
open CategoryTheory AlgebraicGeometry TopologicalSpace
open GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.Mean4O.CombForm
open scoped ContDiff
variable {F : Type} [Field F] [NumberField F] {Y : Var F} {e e' : ℕ} {X X' : Type} [TopologicalSpace X]
  [TopologicalSpace X'] {A : FinHolAtlas e X} {A' : FinHolAtlas e' X'}

theorem GlobalTheory.ArDegIndep.CurvOther.transfer_gen {σ σ' : F →+* ℂ} (hσ : σ' = σ) (pt : X ≃ₜ Pts Y σ) (pt' : X' ≃ₜ Pts Y σ')
    (hA : IsAlgAtlas (tAtlas A pt)) (hA' : IsAlgAtlas (tAtlas A' pt')) {ι : Type} [Fintype ι] {Δ : ι → Y.Dv}
    (m m' : ∀ i τ, (cxSt F).Met Y τ (Δ i)) (hm : ∀ i τ v, PosAt (m i τ) v) (hm' : ∀ i τ v, PosAt (m' i τ) v)
    (Q : ι → LocPot X) (hQ : ∀ i, IsPot pt (m i σ) (Q i) ∧ IsPotential A (Q i))
    (Q' : ι → LocPot X') (hQ' : ∀ i, IsPot pt' (m' i σ') (Q' i) ∧ IsPotential A' (Q' i)) (s : ι → ℝ)
    (th : LocPot X) (hth : IsPotential A th)
    (hthQ : ∀ j, ∀ y ∈ (A.chart j).target, ∀ w, leviAt A th j y w = ∑ i, s i * leviAt A (Q i) j y w)
    (th' : LocPot X') (hth' : IsPotential A' th')
    (hthQ' : ∀ j, ∀ y ∈ (A'.chart j).target, ∀ w, leviAt A' th' j y w = ∑ i, s i * leviAt A' (Q' i) j y w)
    (Zs : ∀ τ, Set (Pts Y τ)) {Z : Set X} {Z' : Set X'} (hZ : ∀ z, z ∈ Z ↔ pt z ∈ Zs σ)
    (hZ' : ∀ z, z ∈ Z' ↔ pt' z ∈ Zs σ') (hZc : IsClosed Z') (ρ ρ' : ∀ τ, Pts Y τ → ℝ) {r : X → ℝ} {r' : X' → ℝ}
    (hr : ∀ z, z ∉ Z → r z = ρ σ (pt z)) (hr' : ∀ z, z ∉ Z' → r' z = ρ' σ' (pt' z)) {K : ℝ} (hK : 0 < K)
    (hcmp : ∀ v, v ∉ Zs σ → Real.log (ρ' σ v) ≤ K * Real.log (ρ σ v) ∧ Real.log (ρ σ v) ≤ K * Real.log (ρ' σ v))
    (hr1 : ∀ z, z ∉ Z' → 1 ≤ Real.log (r' z)) {b' : LocPot X'} {p' : X' → ℝ} (hpoin : IsPoin A' Z' r' b' p') :
    ∃ (b : LocPot X) (p : X → ℝ), IsPoin A Z r b p ∧ ∀ (mR : ∀ i τ, (cxSt F).Met Y τ (Δ i)) (ψ : X → ℝ) (ψ' : X' → ℝ)
      (t : ℝ), A'.Smooth ψ' → (∀ z, ψ z = ∑ i, (-s i) * lnRatio (mR i σ) (m i σ) (pt z)) →
      (∀ z, ψ' z = ∑ i, (-s i) * lnRatio (mR i σ') (m' i σ') (pt' z)) →
      PshOff A' Z' (th' + LocPot.ofFun ψ' + (b' + LocPot.ofFun p').rsmul t) →
      PshOff A Z (th + LocPot.ofFun ψ + (b + LocPot.ofFun p).rsmul t) := by sorry
