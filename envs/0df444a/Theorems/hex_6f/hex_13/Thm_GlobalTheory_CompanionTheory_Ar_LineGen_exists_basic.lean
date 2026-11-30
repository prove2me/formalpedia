-- Prove2me | Theorems.hex_6f.hex_13.Thm_GlobalTheory_CompanionTheory_Ar_LineGen_exists_basic
-- name    : GlobalTheory.CompanionTheory.Ar.LineGen.exists_basic
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:16:24.528196+00:00
-- url     : https://prove2.me/theorems/6f134880-5642-4138-9b8a-6bb565f68edb
-- title:
--   Line Gen: exists basic
-- statement:
--   The Line Gen construction uses the exists basic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LineBundleGlobalGenerators.lean#L64-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LineBundleGlobalGenerators.lean#L64-L83

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_71.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PieceLocalizationAtElementStatement
import Definitions.hex_36.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineBundleGlobalGenerators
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LineGen
open GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}

theorem GlobalTheory.CompanionTheory.Ar.LineGen.exists_basic (hg : IsCptGen ξ) {U : X.Opens} {R : Subring Ω} (hP : IsPiece ξ U R) (p : Cpt ξ)
    (hp : p.1 ∈ U) (V : X.Opens) (hV : p.1 ∈ V) :
    ∃ g ∈ R, g ≠ 0 ∧ unitAt ξ p g ∧ ∀ q : Cpt ξ, q.1 ∈ U → unitAt ξ q g → q.1 ∈ V := by sorry
