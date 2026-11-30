-- Prove2me | Theorems.hex_53.hex_26.Thm_LevelTowerAlt_MuLocal_form_quotWedge
-- name    : LevelTowerAlt.MuLocal.form_quotWedge
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:50:35.940841+00:00
-- url     : https://prove2.me/theorems/5326df1d-595b-5e00-9adc-d50a6a65bad0
-- title:
--   Mu Local: form quot Wedge
-- statement:
--   The Mu Local construction uses the form quot Wedge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/MuFrameNormLine.lean#L68-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/MuFrameNormLine.lean#L68-L81

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_a7.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PMuLineNormEq
import Definitions.hex_25.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PMuFrameExists
import Definitions.hex_c8.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PWedgeTransition
import Definitions.hex_9a.hex_8f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_MuFrameNormLine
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
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
open LevelTowerAlt LevelTowerAlt.MuLocal
open MvPolynomial GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree.WedgeTransition
open scoped ComplexOrder
variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {F : Submodule Ω V} {N j : ℕ} {hj : j ≤ N}
  {b b' : Fin N → V} {S : Matrix (Fin N) (Fin N) Ω}

theorem LevelTowerAlt.MuLocal.form_quotWedge (hb' : Submodule.span Ω (Set.range (b' ∘ Fin.castLE hj)) = F)
    (hS : ∀ q, b q = ∑ p, S p q • b' p) (ℓ : ⋀[Ω]^(N - j) (V ⧸ F) →ₗ[Ω] Ω) :
    ℓ (quotWedge F hj b) = (S.submatrix (tailIdx hj) (tailIdx hj)).det * ℓ (quotWedge F hj b') := by sorry
