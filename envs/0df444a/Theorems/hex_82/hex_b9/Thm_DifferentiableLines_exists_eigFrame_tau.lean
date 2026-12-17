-- Prove2me | Theorems.hex_82.hex_b9.Thm_DifferentiableLines_exists_eigFrame_tau
-- name    : DifferentiableLines.exists_eigFrame_tau
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:22:16.821306+00:00
-- url     : https://prove2.me/theorems/82b976a0-9577-58df-a4ee-be1f15817111
-- title:
--   Differentiable Lines: exists eig Frame tau
-- statement:
--   The Differentiable Lines construction uses the exists eig Frame tau property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ProjectiveValuations/ExistsFrBorOfMatches.lean#L96-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ProjectiveValuations/ExistsFrBorOfMatches.lean#L96-L129

import Definitions.hex_e6.hex_3d.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_OpenImmersionCompStructureEqGeneric
import Definitions.hex_10.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TendstoPowMulExp
import Definitions.hex_c2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramePointEigenframe
import Definitions.hex_79.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLieEigenspaceFrameFlagCoverChartDomain
import Definitions.hex_cd.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValueWeightSectionFlagSpaceEqRuleAtFramedPoint
import Definitions.hex_cf.hex_30.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_ExistsFrBorOfMatches
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.OntoDef GlobalTheory.CompHS
open GlobalTheory.CompanionTheory.Ar.HolExt
noncomputable section
open DifferentiableLines
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {r : ℕ} {σ : c.F →+* ℂ}
open Limits GlobalTheory.CxPts Filter Topology GlobalTheory.ShFam GlobalTheory.ShFam.BdArc GlobalTheory.Toroidal MonoidalCategory CartesianMonoidalCategory
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 800000

theorem DifferentiableLines.exists_eigFrame_tau (T : TorFlag Xo c) {W : T.X.YY.Opens} (hW : IsAffineOpen W) [IsDomain Γ(T.X.YY, W)]
    {φ : c.F →+* Γ(T.X.YY, W)} (hφ : GlobalTheory.FlagMod.tau hW ≫ flagStr T.X = spMap φ) (k : T.X.F.J)
    (hz : ⊤ ≤ GlobalTheory.FlagMod.tau hW ⁻¹ᵁ T.X.F.U k) {x' : Sp Γ(T.X.YY, W) ⟶ T.Y.X} (hx : GlobalTheory.FlagMod.tau hW ≫ T.X.π = x') :
    ∃ fr : EigFrame T.Y φ x', ∀ τ j, fr.v τ j = (ReciprocityTheory.ChartRestriction.G.PullbackSections.tv (T.X.F.vecAt k _ hz hx τ j)).left := by sorry
