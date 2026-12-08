-- Prove2me | Theorems.hex_51.hex_03.Thm_GlobalTheory_DetExtendZero_extValue_unique
-- name    : GlobalTheory.DetExtendZero.extValue_unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:34:37.471861+00:00
-- url     : https://prove2.me/theorems/5103a12a-cdb9-5cbd-8b02-e112ab65000e
-- title:
--   Det Extend Zero: ext Value unique
-- statement:
--   The Det Extend Zero construction uses the ext Value unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DeterminantSectionRule.lean#L214-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DeterminantSectionRule.lean#L214-L220

import Mathlib
import Definitions.hex_9c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FibreIff
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_17.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeterminantSectionRule
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.CM GlobalTheory.FlatDegreeCompare Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory.FlatRow
open GlobalTheory GlobalTheory.DetExtendZero
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Geo.Tor.Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {Y : Model Xo c (RingHom.id c.F)} {U : (Xo.XF c).Opens} {τ : E →+* ℂ}
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']

theorem GlobalTheory.DetExtendZero.extValue_unique (hT : EigStable Y.t c) (hU : IsOpen (FramedFlatCoordinates.compactification Y U))
    {sig : FramedFlatCoordinates.Rule Y U τ} {φ : c.F →+* R} {x : Sp R ⟶ Y.X}
    {v : Fin Dw.p → (FramedFlatCoordinates.epsAt x ⟶ Y.t.G)} {w : Fin Dw.q → (FramedFlatCoordinates.epsAt x ⟶ Y.t.G)}
    (h : RamifiedPlacesSplitEigen.IsFrame Y τ φ x v w) {r r' : R} (hr : IsExtValue sig φ x v w r) (hr' : IsExtValue sig φ x v w r') :
    r = r' := by sorry
