-- Prove2me | Theorems.hex_4c.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_HFlag_omP_ext
-- name    : GlobalTheory.CompanionTheory.Ar.HFlag.omP_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:33:49.778998+00:00
-- url     : https://prove2.me/theorems/4cc78dd9-ffbd-5937-b25a-207e33f8d4cd
-- title:
--   HFlag: om P ext
-- statement:
--   The HFlag construction uses the om P ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCompFieldExtension.lean#L121-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCompFieldExtension.lean#L121-L161

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_58.hex_b7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsChartOfLineBundle
import Definitions.hex_44.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeVectorBundlePullbackStatement
import Definitions.hex_db.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtNoetherianModelNoetherianStatement
import Definitions.hex_9e.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormalCptIffNormalSchemeStatement
import Definitions.hex_ac.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeDominantCompatStatement
import Definitions.hex_97.hex_02.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateWeilPullbackStatement
import Definitions.hex_6e.hex_58.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeConstantRankStatement
import Definitions.hex_b7.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimitiveRootHodgeCptStatement
import Definitions.hex_64.hex_71.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCompFieldExtension
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HFlag

theorem GlobalTheory.CompanionTheory.Ar.HFlag.omP_ext : Out.WeilSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (S : Finset ℕ) (Ω Ω' : Type) [Field Ω] [CharZero Ω] [Field Ω'] [CharZero Ω'] (i : Ω →+* Ω') (K K' : Type) [Fintype K] [Fintype K'] (J : K → Type) (J' : K' → Type) [∀ k, Fintype (J k)] [∀ k, Fintype (J' k)] (y : (Σ k, J k) → Ω) (y' : (Σ k, J' k) → Ω') (A : HodgeCpt Y S y) (A' : HodgeCpt Y S y') (g : A'.X ⟶ A.X) (m : SABMap A'.t A.t g) (j₁ : A.Li →+ A'.Li) (y₀ : Sp Ω ⟶ Xo.XF c) (p : ℕ), p ∈ S → GlobalTheory.CompanionTheory.Ar.Dominates A'.ξ A.ξ g i → A'.f = g ≫ A.f → A'.R = A.R → IsExtOver i j₁ → (∀ v, (A'.M.pt (j₁ v)).left ≫ m.φ = spMap (dualMap i) ≫ (A.M.pt v).left) → A.ξ ≫ A.f = y₀ ≫ Y.j → (∃ ζ : Ω, IsPrimitiveRoot ζ (p ^ A.R p)) → (HT.omP A p).IsVBOn {q | InFibre A.ξ p q} (Module.finrank Ω A.Li) ⊤ → (HT.omP A' p).IsVBOn {q | InFibre A'.ξ p q} (Module.finrank Ω' A'.Li) ⊤ := by sorry
