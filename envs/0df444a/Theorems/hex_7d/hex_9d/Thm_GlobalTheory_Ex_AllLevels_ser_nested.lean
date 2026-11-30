-- Prove2me | Theorems.hex_7d.hex_9d.Thm_GlobalTheory_Ex_AllLevels_ser_nested
-- name    : GlobalTheory.Ex.AllLevels.ser_nested
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:05:02.760698+00:00
-- url     : https://prove2.me/theorems/7d9df13c-3ac3-5362-8adc-90efbde86b0c
-- title:
--   All Levels: ser nested
-- statement:
--   The All Levels construction uses the ser nested property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ThetaPointsAllPrimePowerLevelsOfSingleObject.lean#L17-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ThetaPointsAllPrimePowerLevelsOfSingleObject.lean#L17-L45

import Mathlib
import Definitions.hex_90.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFullAll
import Definitions.hex_9d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteAlgClosedFieldPowerSeriesExtensionStatement
import Definitions.hex_56.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_QvalAddTowerStatement
import Definitions.hex_56.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistTxNestStatement
import Definitions.hex_fb.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValuesStatement
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_49.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPointsAllPrimePowerLevelsOfSingleObject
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
open GlobalTheory GlobalTheory.Ex
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.AllLevels

theorem GlobalTheory.Ex.AllLevels.ser_nested {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H}
    {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {O' : Type} [CommRing O'] [IsDomain O'] {b : O →+* O'}
    {a : ArcIn D l β O' b} {K : Type} [Field K] [IsAlgClosed K] [Algebra (FractionRing O') K] [Algebra (PowerSeries O') K]
    [FaithfulSMul (PowerSeries O') K] [Algebra.IsAlgebraic (PowerSeries O') K] (S : Ser a K (algebraMap _ K))
    (r m : ℕ) (hr : Odd r) (hm : Odd m) : ∃ c : Kˣ, ∀ x, S.v (r * m) (r • x) = c * S.v m x := by sorry
