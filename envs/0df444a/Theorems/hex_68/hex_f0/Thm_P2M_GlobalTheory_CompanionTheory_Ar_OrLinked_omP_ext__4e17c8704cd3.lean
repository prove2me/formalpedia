-- Prove2me | Theorems.hex_68.hex_f0.Thm_P2M_GlobalTheory_CompanionTheory_Ar_OrLinked_omP_ext__4e17c8704cd3
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_OrLinked_omP_ext__4e17c8704cd3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:12:05.839963+00:00
-- url     : https://prove2.me/theorems/68f04956-61ce-5a6b-8a22-262b63665903
-- title:
--   P2 M Global Theory Companion Theory Ar Or Linked om P ext  4e17c8704cd3: P2 M Global Theory Companion Theory Ar Or Linked om P ext  4e17c8704cd3
-- statement:
--   The P2 M Global Theory Companion Theory Ar Or Linked om P ext  4e17c8704cd3 construction uses the P2 M Global Theory Companion Theory Ar Or Linked om P ext  4e17c8704cd3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RootOriginComparisonSubset.lean#L452-L514
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RootOriginComparisonSubset.lean#L452-L514

import Mathlib
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_42.hex_ab.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitComps
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_0f.hex_31.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArMonoReline
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Definitions.hex_69.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarCommonCoverStatement
import Definitions.hex_b5.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFieldExtensionStatement
import Definitions.hex_7f.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentTwistLatticeCompat
import Definitions.hex_a7.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentTwistAutomorphism
import Definitions.hex_26.hex_13.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HodgeComponentFactorPointStatement
import Definitions.hex_64.hex_71.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCompFieldExtension
import Definitions.hex_1d.hex_10.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullTorsionIntegrallyClosed
import Definitions.hex_0a.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullTorsionIntegrallyClosedStatement
import Definitions.hex_da.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OmegaLatticeDominantCompatStatement
import Definitions.hex_cf.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianSchemePointObjectStatement
import Definitions.hex_ab.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFieldExtension
import Definitions.hex_fe.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProperSemiAbelianFamily
import Definitions.hex_db.hex_71.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootOriginComparisonSubset
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open MvPolynomial Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm blockFnField)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
open GlobalTheory.CompanionTheory.Ar.Num
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.OrLinked
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}

theorem P2M_GlobalTheory_CompanionTheory_Ar_OrLinked_omP_ext__4e17c8704cd3 {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ} {Ω Ω' : Type} [Field Ω] [CharZero Ω]
    [Field Ω'] [CharZero Ω'] (i : Ω →+* Ω') {K K' : Type} [Fintype K] [Fintype K'] {J : K → Type} {J' : K' → Type}
    [∀ k, Fintype (J k)] [∀ k, Fintype (J' k)] {y : (Σ k, J k) → Ω} {y' : (Σ k, J' k) → Ω'} (A : HodgeCpt Y S y)
    (A' : HodgeCpt Y S y') (g : A'.X ⟶ A.X) (m : SABMap A'.t A.t g) (j₁ : A.Li →+ A'.Li) (y₀ : Sp Ω ⟶ Xo.XF c)
    (p : ℕ) (hp : p ∈ S) (hd : GlobalTheory.CompanionTheory.Ar.Dominates A'.ξ A.ξ g i) (hf : A'.f = g ≫ A.f) (hR : A'.R = A.R)
    (hext : IsExtOver i j₁) (hpt : ∀ v, (A'.M.pt (j₁ v)).left ≫ m.φ = spMap (dualMap i) ≫ (A.M.pt v).left)
    (hy : A.ξ ≫ A.f = y₀ ≫ Y.j)
    (h : (HT.omP A p).IsVBOn {q | InFibre A.ξ p q} (Module.finrank Ω A.Li) ⊤) :
    (HT.omP A' p).IsVBOn {q | InFibre A'.ξ p q} (Module.finrank Ω' A'.Li) ⊤ := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«OrLinked».«omP_ext'» := P2M_GlobalTheory_CompanionTheory_Ar_OrLinked_omP_ext__4e17c8704cd3
