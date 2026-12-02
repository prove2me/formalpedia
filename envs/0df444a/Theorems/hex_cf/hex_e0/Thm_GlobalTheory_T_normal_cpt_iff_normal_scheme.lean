-- Prove2me | Theorems.hex_cf.hex_e0.Thm_GlobalTheory_T_normal_cpt_iff_normal_scheme
-- name    : GlobalTheory.T.normal_cpt_iff_normal_scheme
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T16:03:40.183158+00:00
-- url     : https://prove2.me/theorems/cfe04e1c-3ef9-520b-9f0d-07bbde748a06
-- title:
--   T: normal cpt iff normal scheme
-- statement:
--   The T construction uses the normal cpt iff normal scheme property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NormalCptIffNormalSchemeStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NormalCptIffNormalSchemeStatement.lean#L12-L13

import Mathlib
import Definitions.hex_5d.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormalCptIffNormalScheme
import Mathlib
import Definitions.hex_87.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrData
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_47.hex_d6.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFullLevelAt
import Definitions.hex_9e.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormalCptIffNormalSchemeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.XR
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.normal_cpt_iff_normal_scheme : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Sp Ω ⟶ X), IsCptGen ξ → (∀ q : X, GlobalTheory.CompanionTheory.Ar.genPt ξ ⤳ q) → IsIntegral X ∧ (Flat.NormalCpt ξ ↔ _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme X) := by sorry
