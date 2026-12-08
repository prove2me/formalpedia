-- Prove2me | Theorems.hex_93.hex_94.Thm_GlobalTheory_DetExtendZero_IsExtValue_change
-- name    : GlobalTheory.DetExtendZero.IsExtValue.change
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:33:34.578737+00:00
-- url     : https://prove2.me/theorems/9394f84c-4ec7-53b2-bfda-46ecd52329a0
-- title:
--   Is Ext Value: change
-- statement:
--   The Is Ext Value construction uses the change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DeterminantSectionRule.lean#L238-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DeterminantSectionRule.lean#L238-L265

import Mathlib
import Definitions.hex_9c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FibreIff
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_17.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeterminantSectionRule
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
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

theorem GlobalTheory.DetExtendZero.IsExtValue.change (hT : EigStable Y.t c) (hU : IsOpen (FramedFlatCoordinates.compactification Y U))
    {sig : FramedFlatCoordinates.Rule Y U τ} (hs : sig ∈ FramedFlatCoordinates.sections Y U τ) {φ : c.F →+* R} {x : Sp R ⟶ Y.X}
    {v v' : Fin Dw.p → (FramedFlatCoordinates.epsAt x ⟶ Y.t.G)} {w w' : Fin Dw.q → (FramedFlatCoordinates.epsAt x ⟶ Y.t.G)}
    {M : Matrix (Fin Dw.p) (Fin Dw.p) R} {N : Matrix (Fin Dw.q) (Fin Dw.q) R}
    (h : RamifiedPlacesSplitEigen.IsFrame Y τ φ x v w) (h' : RamifiedPlacesSplitEigen.IsFrame Y τ φ x v' w') (hM : ∀ i, RamifiedPlacesSplitEigen.IsCombAt (M i) v (v' i))
    (hN : ∀ i, RamifiedPlacesSplitEigen.IsCombAt (N i) w (w' i)) {r r' : R} (hr : IsExtValue sig φ x v w r)
    (hr' : IsExtValue sig φ x v' w' r') : r * N.det = r' * M.det := by sorry
