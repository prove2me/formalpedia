-- Prove2me | Theorems.hex_86.hex_55.Thm_GlobalTheory_GenericChart_exists_secOn_of_isOpenImmersion
-- name    : GlobalTheory.GenericChart.exists_secOn_of_isOpenImmersion
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:48:40.99843+00:00
-- url     : https://prove2.me/theorems/8655cdad-2a48-5063-9457-89850d65a8c7
-- title:
--   Generic Chart: exists sec On of is Open Immersion
-- statement:
--   The Generic Chart construction uses the exists sec On of is Open Immersion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsModelChartGenericPointComponent.lean#L32-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsModelChartGenericPointComponent.lean#L32-L62

import Mathlib
import Definitions.hex_b6.hex_72.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_MatrixTwoByTwoCongr
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_2b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsChartLieBasisMatrices
import Definitions.hex_5f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsDenomOfIsAffineOpen
import Definitions.hex_01.hex_59.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsModelChartGenericPointComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.GenericChart

theorem GlobalTheory.GenericChart.exists_secOn_of_isOpenImmersion {X₀ X : Scheme.{0}} (q : X₀ ⟶ X) [IsOpenImmersion q] (L : LB X)
    (V₀ : X₀.Opens) (V : X.Opens) (hV : V ≤ q.opensRange) (hV₀ : q ⁻¹ᵁ V ≤ V₀)
    (θ : ∀ J, Γ(X₀, V₀ ⊓ (L.pull q).U J)) (hθ : θ ∈ secOn (L.pull q) V₀) :
    ∃ θ' ∈ secOn L V, ∀ (z : X₀) (i : L.ι), q z ∈ V → z ∈ X₀.basicOpen (θ fun _ => i) →
      q z ∈ X.basicOpen (θ' i) := by sorry
