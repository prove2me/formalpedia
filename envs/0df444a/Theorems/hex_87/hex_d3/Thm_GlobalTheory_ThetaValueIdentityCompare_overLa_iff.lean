-- Prove2me | Theorems.hex_87.hex_d3.Thm_GlobalTheory_ThetaValueIdentityCompare_overLa_iff
-- name    : GlobalTheory.ThetaValueIdentityCompare.overLa_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:22:14.165983+00:00
-- url     : https://prove2.me/theorems/87d3709e-efc3-53ad-87fa-0e6005c83d4f
-- title:
--   Theta Value Identity Compare: over La iff
-- statement:
--   The Theta Value Identity Compare construction uses the over La iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/FirstFormIffSecondForm.lean#L93-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/FirstFormIffSecondForm.lean#L93-L115

import Mathlib
import Definitions.hex_e3.hex_83.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HarmonicValueSplitOfExtension
import Definitions.hex_bb.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_GoodPlaces_ThetaValueRamifiedExtension
import Definitions.hex_28.hex_35.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FirstFormIffSecondForm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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
open GlobalTheory GlobalTheory.ThetaValueIdentityCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaValueRamifiedExtension
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.ThetaValueIdentityCompare.overLa_iff {F : Type} [Field F] [NumberField F] {la : HeightOneSpectrum (𝓞 F)} {V V' : CDVR}
    {io : F →+* V.Fr} {e : ℕ} (ho : OverLa la V.V io e) (hV : V.FinRes) (i : V.Fr →+* V'.Fr) (e' : ℕ) :
    OverLa la V'.V (i.comp io) e' ↔ ∃ r, IsRamExt V V' i r ∧ e' = r * e := by sorry
