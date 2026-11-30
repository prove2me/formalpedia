-- Prove2me | Theorems.hex_57.hex_5f.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Roots_rootLines
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FMX.Roots.rootLines
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:09:05.742646+00:00
-- url     : https://prove2.me/theorems/575f5a75-b31c-520c-aa9e-51e5e4793d39
-- title:
--   Roots: root Lines
-- statement:
--   The Roots construction uses the root Lines property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameHeightFormula.lean#L208-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameHeightFormula.lean#L208-L215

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

theorem GlobalTheory.CompanionTheory.Ar.PB.FMX.Roots.rootLines : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (S : Finset ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (K₀ : Type) [Fintype K₀] (J₀ : K₀ → Type) [∀ k, Fintype (J₀ k)] (x₀ : (Σ k, J₀ k) → Ω) (𝔐 : HodgeCpt Y S x₀) (bW : WBases 𝔐) (bO : OmBases 𝔐) (n m : CMType H ⊕ CMType H → ℕ) (φ : ∀ s, Fin (n s) → Module.Dual Ω (EE 𝔐)), FormsOK 𝔐 bW bO m φ → CoordTie ℤ 𝔐.ξ (seg (xb (p := D.p) (q := D.q) (aOf 𝔐 bW bO φ) x₀)) → ∀ (h : ModelOK (aOf 𝔐 bW bO φ) x₀ m) (𝔐' : HodgeCpt Y S (yv (p := D.p) (q := D.q) (aOf 𝔐 bW bO φ) x₀)) (pr : 𝔐'.X ⟶ 𝔐.X) (j : 𝔐.Li →+ 𝔐'.Li) (Fl : 𝔐'.Flag), HodgeOver 𝔐' 𝔐 pr (algebraMap Ω (GenField Ω (rk (CMType H) D.p D.q))) j → Submodule.span (GenField Ω (rk (CMType H) D.p D.q)) (Set.range j) = ⊤ → (∀ s, 𝔐'.V s = (𝔐.V s).pull 𝔐'.ξ pr j) → ColFlags 𝔐 bW bO j Fl → ∃ xdeg : CMType H × Fin (D.p + D.q) → (K₀ ⊕ StepIx (CMType H) D.p D.q) → ℤ, Fl.RootLines xdeg (fun _ => 1) ∧ ∀ τ i, (model (aOf 𝔐 bW bO φ) x₀ m h).dy (τ, i) = -∑ k ∈ Finset.Iic i, xdeg (τ, k) := by sorry
