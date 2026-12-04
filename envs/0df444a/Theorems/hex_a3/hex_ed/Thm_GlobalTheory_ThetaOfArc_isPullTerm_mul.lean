-- Prove2me | Theorems.hex_a3.hex_ed.Thm_GlobalTheory_ThetaOfArc_isPullTerm_mul
-- name    : GlobalTheory.ThetaOfArc.isPullTerm_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:50:39.509761+00:00
-- url     : https://prove2.me/theorems/a3ed73b2-e78d-5da0-9920-6e0d7ac309cc
-- title:
--   Theta Of Arc: is Pull Term mul
-- statement:
--   The Theta Of Arc construction uses the is Pull Term mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsUniqueThetaOf.lean#L102-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsUniqueThetaOf.lean#L102-L109

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_9c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtSecIsMul
import Definitions.hex_9d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueThetaOf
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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory GlobalTheory.ThetaOfArc
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection GlobalTheory.ThetaUnit IsLocalRing

theorem GlobalTheory.ThetaOfArc.isPullTerm_mul {R A : Type} [CommRing R] [IsDomain R] [CommRing A] {D : DegPre R} {B₀ : Scheme.{0}}
    {M₀ : LB B₀} {φ : D.P.A.left ⟶ B₀} {w : LB.Iso D.P.L (M₀.pull φ)} {th th' : M₀.Sec} (q : B₀ ⟶ Sp A)
    (f : A →+* R) (hq : φ ≫ q = D.P.A.hom ≫ spMap f) (r : A) (hm : ∀ j, th'.f j = constFn q _ r * th.f j)
    {t t' : D.SecB 1 0} (h : IsPullTerm D φ w th t) (ht : SecIsMul D.P.A.hom (f r) t' t) :
    IsPullTerm D φ w th' t' := by sorry
