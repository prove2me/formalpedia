-- Prove2me | Theorems.hex_ad.hex_ea.Thm_SheetDecomposition_ChartForm_genMap_germ
-- name    : SheetDecomposition.ChartForm.genMap_germ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:03:38.56224+00:00
-- url     : https://prove2.me/theorems/adea65bf-acf0-4c1b-850c-59ef548c8b9f
-- title:
--   Chart Form: gen Map germ
-- statement:
--   The Chart Form construction uses the gen Map germ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/ChartMeetsForm.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/ChartMeetsForm.lean#L11-L14

import Definitions.hex_3a.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUnique
import Definitions.hex_e0.hex_02.Def_Development_WeilBound_CoreStatements_VolumeEquality_ChartMeetsForm
import Theorems.hex_8a.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_CoordLoc_genMap_germ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition SheetDecomposition.ChartForm
open AlgebraicGeometry CategoryTheory MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TiePoints
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}

theorem SheetDecomposition.ChartForm.genMap_germ (V : X.Opens) (f : Γ(X, V)) (p : Cpt ξ) (hp : p.1 ∈ V) (hg : genPt ξ ∈ V) :
    genMap ξ p (X.presheaf.germ V p.1 hp f) = (Scheme.stalkClosedPointTo ξ).hom (X.presheaf.germ V (genPt ξ) hg f) := by sorry
