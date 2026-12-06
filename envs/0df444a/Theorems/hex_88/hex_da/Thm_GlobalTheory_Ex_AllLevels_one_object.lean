-- Prove2me | Theorems.hex_88.hex_da.Thm_GlobalTheory_Ex_AllLevels_one_object
-- name    : GlobalTheory.Ex.AllLevels.one_object
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:07:32.07223+00:00
-- url     : https://prove2.me/theorems/88da29f2-e260-5f59-a087-3618601fdbc4
-- title:
--   All Levels: one object
-- statement:
--   The All Levels construction uses the one object property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ThetaPointsAllPrimePowerLevelsOfSingleObject.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ThetaPointsAllPrimePowerLevelsOfSingleObject.lean#L47-L49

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

theorem GlobalTheory.Ex.AllLevels.one_object : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → AllA fun {E} _ _ _ {H} {D} {l} {Xo} {c} {W₀} Y {O'} _ _ {b} a => ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra (FractionRing O') K] [Algebra (PowerSeries O') K] [FaithfulSMul (PowerSeries O') K] [Algebra.IsAlgebraic (PowerSeries O') K], (∀ x, algebraMap (FractionRing O') K (algebraMap O' _ x) = algebraMap (PowerSeries O') K (PowerSeries.C x)) → ∀ (S : Ser a K (algebraMap _ K)) (n : ℕ), n.Prime → Odd n → (∀ j, 2 ≤ j → ∃ o : Full D K, o.ρ = S.A.ρ ∧ o.I.ζ ((n ^ j) ^ 2) = S.A.I.ζ ((n ^ j) ^ 2) ∧ o.Theta (n ^ j) (S.v (n ^ j))) → ∃ o : Full D K, o.ρ = S.A.ρ ∧ ∀ j, o.I.ζ (n ^ j) = S.A.I.ζ (n ^ j) ∧ o.Theta (n ^ j) (S.v (n ^ j)) := by sorry
