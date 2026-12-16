-- Prove2me | Theorems.hex_90.hex_a3.Thm_RootFieldNumerics_FV_exists_gram
-- name    : RootFieldNumerics.FV.exists_gram
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T13:42:54.658541+00:00
-- url     : https://prove2.me/theorems/90a3832b-4bfc-5add-a282-774c5a3e603c
-- title:
--   FV: exists gram
-- statement:
--   The FV construction uses the exists gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ExistsModelOfEq.lean#L134-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ExistsModelOfEq.lean#L134-L192

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_ec.hex_52.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLie
import Definitions.hex_61.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PairSumFrameAtPoint
import Definitions.hex_8b.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspVolumeLimit
import Definitions.hex_7c.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_InteriorPointPolarisedStatement
import Definitions.hex_b6.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixChangeFrameStatement
import Definitions.hex_99.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_InteriorPointLatticeDataStatement
import Definitions.hex_3e.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FibreLatticeLinearEquivStatement
import Definitions.hex_06.hex_78.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsModelOfEq
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_ce.hex_59.Thm_GlobalTheory_ZJ_TestNorm_IsLift_centre
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open scoped ComplexOrder
set_option backward.isDefEq.respectTransparency false
noncomputable section
open RootFieldNumerics
open RootFieldNumerics.FV
open GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramEx
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H} {Xo : Moduli D l}
  {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ} {Ω : Type} [Field Ω] {K : Type} [Fintype K]
  {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}

theorem RootFieldNumerics.FV.exists_gram (𝔐 : HodgeCpt Y S y) {z : Sp ℂ ⟶ 𝔐.X} (hz : 𝔐.Interior z) (s : CMType H ⊕ CMType H) {N : ℕ}
    {b : Fin N → 𝔐.Li} (hb : (𝔐.V s).IsFrameAt b ⟨centre z, 𝔐.all _⟩) :
    (∀ k, b k ∈ 𝔐.Vgen s) ∧ ∃ Γ : Matrix (Fin N) (Fin N) ℂ, 𝔐.M.GramAt 𝔐.t.PP.L z b Γ ∧ Γ.PosDef := by sorry
