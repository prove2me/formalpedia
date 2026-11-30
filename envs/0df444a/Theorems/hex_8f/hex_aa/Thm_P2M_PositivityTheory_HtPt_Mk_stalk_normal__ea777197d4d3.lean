-- Prove2me | Theorems.hex_8f.hex_aa.Thm_P2M_PositivityTheory_HtPt_Mk_stalk_normal__ea777197d4d3
-- name    : P2M_PositivityTheory_HtPt_Mk_stalk_normal__ea777197d4d3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:46:38.313515+00:00
-- url     : https://prove2.me/theorems/8faa74fe-ba6f-59d9-a4ce-0a28b9ce7dda
-- title:
--   P2 M Positivity Theory Ht Pt Mk stalk normal  ea777197d4d3: P2 M Positivity Theory Ht Pt Mk stalk normal  ea777197d4d3
-- statement:
--   The P2 M Positivity Theory Ht Pt Mk stalk normal  ea777197d4d3 construction uses the P2 M Positivity Theory Ht Pt Mk stalk normal  ea777197d4d3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MkChart.lean#L26-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MkChart.lean#L26-L40

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_d6.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsStalkFractionOfGenericStatement
import Definitions.hex_6a.hex_ed.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MkChart
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp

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
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mk

theorem P2M_PositivityTheory_HtPt_Mk_stalk_normal__ea777197d4d3 {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} (hξ : IsCptGen ξ)
    (hN : Flat.NormalCpt ξ) (q : Cpt ξ) : ∃ (_ : IsDomain (X.presheaf.stalk q.1)),
      IsIntegrallyClosed (X.presheaf.stalk q.1) ∧ ∃ κ : FractionRing (X.presheaf.stalk q.1) ≃+* Ω,
        κ.toRingHom.comp (algebraMap _ _) = genMap ξ q := by sorry

alias «PositivityTheory».«HtPt».«Mk».«stalk_normal₀» := P2M_PositivityTheory_HtPt_Mk_stalk_normal__ea777197d4d3
