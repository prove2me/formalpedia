-- Prove2me | Theorems.hex_a2.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Roots_step_unit
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FMX.Roots.step_unit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:01:34.237945+00:00
-- url     : https://prove2.me/theorems/a259d042-0454-5c38-84c4-c60b31005dba
-- title:
--   Roots: step unit
-- statement:
--   The Roots construction uses the step unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameHeightFormula.lean#L58-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameHeightFormula.lean#L58-L74

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_58.hex_b7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsChartOfLineBundle
import Definitions.hex_ee.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorRatioRegularOfInverseStatement
import Definitions.hex_d7.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ProdIicBlockDiagDetFactorsStatement
import Definitions.hex_19.hex_68.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EqNegSumIicDifferencesStatement
import Definitions.hex_ad.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RatioSuccessiveNonzeroRegularStatement
import Definitions.hex_97.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ModelMonomialWeightProductStatement
import Definitions.hex_9e.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameTwistCompatStatement
import Definitions.hex_3c.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameTwistDegreeStatement
import Definitions.hex_44.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameHeightFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.Roots
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {p : Cpt ξ}

theorem GlobalTheory.CompanionTheory.Ar.PB.FMX.Roots.step_unit {n r : ℕ} {Fm : Matrix (Fin n) (Fin r) Ω} {U : Matrix (Fin r) (Fin r) Ω}
    {C : Matrix (Fin r) (Fin n) Ω} {Z Xb Xc : Ω} {mm : ℕ} (hZ : Z = Xc ^ mm) (hU : U.BlockTriangular id)
    (hB : ∀ a b, (Fm * U) a b / Z ∈ regAt ξ p) (hC : ∀ a b, C a b ∈ regAt ξ p)
    (hL : ∀ a b, ∑ k, C a k * ((Fm * U) k b / Z) = if a = b then 1 else 0) (hX : unitAt ξ p (Xb / Xc)) (t : Fin r)
    (J₀ : Fin ((t : ℕ) + 1) → Fin n) (hne : (Fm.submatrix J₀ (Fin.castLE t.2)).det ≠ 0)
    (hr : ∀ J : Fin ((t : ℕ) + 1) → Fin n,
      (Fm.submatrix J (Fin.castLE t.2)).det / (Fm.submatrix J₀ (Fin.castLE t.2)).det ∈ regAt ξ p) :
    unitAt ξ p ((∏ l : Fin ((t : ℕ) + 1), U (Fin.castLE t.2 l) (Fin.castLE t.2 l)) *
      (Fm.submatrix J₀ (Fin.castLE t.2)).det / Xb ^ (((t : ℕ) + 1) * mm)) := by sorry
