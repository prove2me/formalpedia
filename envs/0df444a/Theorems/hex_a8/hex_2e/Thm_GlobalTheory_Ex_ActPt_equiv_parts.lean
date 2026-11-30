-- Prove2me | Theorems.hex_a8.hex_2e.Thm_GlobalTheory_Ex_ActPt_equiv_parts
-- name    : GlobalTheory.Ex.ActPt.equiv_parts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:31:43.70407+00:00
-- url     : https://prove2.me/theorems/a82e88a0-2fe6-5c38-af1d-c95ff9fcea96
-- title:
--   Act Pt: equiv parts
-- statement:
--   The Act Pt construction uses the equiv parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ValuesIsoCommActionAbelianPartTorsion.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ValuesIsoCommActionAbelianPartTorsion.lean#L18-L21

import Mathlib
import Definitions.hex_6d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RatTors
import Definitions.hex_22.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationDataTorsionStructureAlgClosed
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_ad.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValuesIsoCommActionAbelianPartTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Trait
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.ActPt
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]

theorem GlobalTheory.Ex.ActPt.equiv_parts {k : ℕ} {p p' : QkPt D F k} (h : QkPt.Equiv D F p p') :
    ∃ z : D.X, p'.y = p.y + k • z ∧ p'.g.b = p.g.b * DegPre.cF D F z := by sorry
