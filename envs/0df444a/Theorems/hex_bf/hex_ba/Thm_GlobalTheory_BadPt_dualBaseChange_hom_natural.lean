-- Prove2me | Theorems.hex_bf.hex_ba.Thm_GlobalTheory_BadPt_dualBaseChange_hom_natural
-- name    : GlobalTheory.BadPt.dualBaseChange_hom_natural
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:43:54.783878+00:00
-- url     : https://prove2.me/theorems/bfba1e01-64a3-5360-b35a-8c8af37f74c3
-- title:
--   Bad Pt: dual Base Change hom natural
-- statement:
--   The Bad Pt construction uses the dual Base Change hom natural property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdivisibleEndomorphismCommuteExtension.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdivisibleEndomorphismCommuteExtension.lean#L14-L18

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_66.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisibleEndomorphismCommuteExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.TwoSeq GlobalTheory.AbDatum GlobalTheory.DeRham GlobalTheory.AbDual GlobalTheory.ConjSeq GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.BadPt
open GlobalTheory.Cris (dp0)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BadPt

theorem GlobalTheory.BadPt.dualBaseChange_hom_natural (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (K : Type) [Field K] [Algebra R K]
    (Γ' : PDivGroup p R) (g' : Γ' ⟶ Γ') :
    dualHom _ _ (PDivGroup.baseChangeMap K g') ≫ (PerfdLat.dualBaseChange K Γ').hom =
      (PerfdLat.dualBaseChange K Γ').hom ≫ PDivGroup.baseChangeMap K (dualHom _ _ g') := by sorry
