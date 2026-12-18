-- Prove2me | Theorems.hex_bc.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_SingCmp_norm_cmp
-- name    : GlobalTheory.CompanionTheory.Ar.SingCmp.norm_cmp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:01:22.299605+00:00
-- url     : https://prove2.me/theorems/bc0d3e66-c092-5eac-8fe9-c06fab932a41
-- title:
--   Sing Cmp: norm cmp
-- statement:
--   The Sing Cmp construction uses the norm cmp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootOriginCompareFirst.lean#L87-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootOriginCompareFirst.lean#L87-L199

import Mathlib
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_1f.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProjectStatement
import Definitions.hex_f0.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootModelFlagCompareStatement
import Definitions.hex_a2.hex_02.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplierLine
import Definitions.hex_04.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorFlag
import Definitions.hex_3f.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFiniteExtension
import Definitions.hex_c8.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductPullbackUniqueStatement
import Definitions.hex_c7.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCompCompareFlagStatement
import Definitions.hex_65.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeSpanProjectionBoundStatement
import Definitions.hex_8e.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationCoordsComplexPointStatement
import Definitions.hex_c4.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SubringCoordsComplexValueStatement
import Definitions.hex_1b.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentBaseChangeCompatStatement
import Definitions.hex_73.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentLatticeMapCompatStatement
import Definitions.hex_a9.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginCompareFirst
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SingCmp
open scoped ComplexOrder Matrix
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.HodgeCpt (rootIdx rootSgn)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S S₀ : Finset ℕ}
  {Ω Ω₀ : Type} [Field Ω] [Field Ω₀] {K K₀ : Type} [Fintype K] [Fintype K₀] {J : K → Type} {J₀ : K₀ → Type}
  [∀ k, Fintype (J k)] [∀ k, Fintype (J₀ k)] {y : (Σ k, J k) → Ω} {y₀ : (Σ k, J₀ k) → Ω₀}

theorem GlobalTheory.CompanionTheory.Ar.SingCmp.norm_cmp (𝔐 : HodgeCpt Y S y) (𝔐₀ : HodgeCpt Y S₀ y₀) (Fl : 𝔐.Flag) (Fl₀ : 𝔐₀.Flag) (i : Ω₀ →+* Ω)
    (hξ : 𝔐.ξ ≫ 𝔐.f = spMap i ≫ 𝔐₀.ξ ≫ 𝔐₀.f)
    (hFl : ∀ s k, (𝔐.M.pt (Fl.b s k)).left ≫ 𝔐.m.φ = spMap (dualMap i) ≫ (𝔐₀.M.pt (Fl₀.b s k)).left ≫ 𝔐₀.m.φ)
    (W : Subring Ω) (φ : W →+* ℂ) (hW : ∀ a : W, φ a ≠ 0 → IsUnit a) (z₁ : Spec (CommRingCat.of ℂ) ⟶ 𝔐.X)
    (z₂ : Spec (CommRingCat.of ℂ) ⟶ 𝔐₀.X) (hI₁ : 𝔐.Interior z₁)
    (h₁ : ∀ (a : Ω) (r : ℂ), ValAt 𝔐.ξ z₁ a r → ∃ h : a ∈ W, φ ⟨a, h⟩ = r)
    (h₂ : ∀ (a : Ω₀) (r : ℂ), ValAt 𝔐₀.ξ z₂ a r → ∃ h : i a ∈ W, φ ⟨_, h⟩ = r)
    (s : CMType H ⊕ CMType H) (idx : Fin (labelRk D s)) {t : Ω} {ν : ℝ} {t₀ : Ω₀} {ν₀ : ℝ}
    (hn : 𝔐.M.IsGrNorm 𝔐.t.PP.L (𝔐.V s) (Fl.b s) idx z₁ t ν)
    (hn₀ : 𝔐₀.M.IsGrNorm 𝔐₀.t.PP.L (𝔐₀.V s) (Fl₀.b s) idx z₂ t₀ ν₀) :
    ∃ a : W, IsUnit a ∧ (a : Ω) * t = i t₀ ∧ ν₀ = ‖φ a‖ * ν := by sorry
