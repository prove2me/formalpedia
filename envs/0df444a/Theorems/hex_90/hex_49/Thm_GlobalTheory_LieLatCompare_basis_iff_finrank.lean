-- Prove2me | Theorems.hex_90.hex_49.Thm_GlobalTheory_LieLatCompare_basis_iff_finrank
-- name    : GlobalTheory.LieLatCompare.basis_iff_finrank
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:31:23.813809+00:00
-- url     : https://prove2.me/theorems/904963d2-cecf-5fc4-9c77-a1d5d71d05ab
-- title:
--   Lie Lat Compare: basis iff finrank
-- statement:
--   The Lie Lat Compare construction uses the basis iff finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsTangentChartOfIsUnivChart.lean#L322-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsTangentChartOfIsUnivChart.lean#L322-L354

import Mathlib
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_d4.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RankLin
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEquivOfIsGrpPullback
import Definitions.hex_b0.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_EigenLatticeRankLie
import Definitions.hex_ae.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsTangentChartOfIsUnivChart
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.LieLatCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Chart GlobalTheory.IndefiniteRowSideFullHecke.EigenLatticeRankLie
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (OAct Host Datum SAB SABMap DetCond LieMult IsLieEigen epsPt epsScale Sp)
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.LieLatCompare.basis_iff_finrank {k A : Type} [Field k] [Group A] {n : ℕ} (T : (Fin n → k) → A) (hT : Function.Injective T)
    (ha : ∀ c c', T (c + c') = T c * T c') (W : Submodule k (Fin n → k)) {P : A → Prop} {Q : k → A → A → Prop}
    (hP : ∀ w, P w ↔ ∃ c ∈ W, w = T c) (hQ : ∀ d u c, Q d u (T c) ↔ u = T (d • c)) (N : ℕ) :
    (∃ v : Fin N → A, (∀ i, P (v i)) ∧ ∀ w, P w →
      ∃! d : Fin N → k, ∃ u : Fin N → A, (∀ i, Q (d i) (u i) (v i)) ∧ w = (List.ofFn u).prod) ↔
      Module.finrank k W = N := by sorry
