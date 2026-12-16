-- Prove2me | Theorems.hex_c7.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_ExRefEff_isEff_of_data
-- name    : GlobalTheory.CompanionTheory.Ar.ExRefEff.isEff_of_data
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:46:06.270492+00:00
-- url     : https://prove2.me/theorems/c796fad8-e4dc-5ade-86c1-910ef7693841
-- title:
--   Ex Ref Eff: is Eff of data
-- statement:
--   The Ex Ref Eff construction uses the is Eff of data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsEffectiveWeightSection.lean#L128-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsEffectiveWeightSection.lean#L128-L207

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_85.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NefPolarizationStatement
import Definitions.hex_72.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptBirationalArithVarStatement
import Definitions.hex_f2.hex_04.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeTensorPowerDegreeStatement
import Definitions.hex_17.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GapN
import Definitions.hex_6d.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GlobalReferenceGapPositiveStatement
import Definitions.hex_28.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ReferenceGeometryMultihomogFormStatement
import Definitions.hex_73.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_Exists
import Definitions.hex_0a.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyBridgeFull
import Definitions.hex_ba.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsEffectiveWeightSection
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ExRefEff
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β₀ : O →+* c.F} {Y : Model Xo c β₀}
open Classical

theorem GlobalTheory.CompanionTheory.Ar.ExRefEff.isEff_of_data (G : RefGeo Y) (n : RootIx D → ℤ) (e : G.Ω) (b : G.Ω) (dβ : G.K → ℕ)
    (i₀ : ∀ k, G.J k) (hi₀ : ∀ k, G.y ⟨k, i₀ k⟩ ≠ 0)
    (he : e ∈ chartLat G.y (fun κ => (∑ r, (-n r) • G.xdeg r) κ - 1 - dβ κ) 1)
    (hb : b ∈ chartLat G.y (fun κ => (dβ κ : ℤ)) 1)
    (hbd : ∀ p : Cpt G.𝔐.ξ, (∀ r : ℕ, r.Prime → ¬ InFibre G.𝔐.ξ r p) → p.1 ∉ abLocus G.𝔐.t.G →
      ∀ cc : ∀ k, G.J k, InChart G.𝔐.ξ (fun c' : ∀ k, G.J k => ∏ k, G.y ⟨k, c' k⟩) cc p →
        ¬ unitAt G.𝔐.ξ p (b * ∏ k, G.y ⟨k, cc k⟩ ^ (-((1 : ℕ) * (dβ k : ℤ))))) :
    G.IsEff n 1 (e * b * (∏ κ ∈ Finset.univ.erase G.k₀, G.y ⟨κ, i₀ κ⟩) * ∏ r, G.e r ^ (-n r)) := by sorry
