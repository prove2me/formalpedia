-- Prove2me | Theorems.hex_74.hex_61.Thm_GlobalTheory_Ex_Arch_exists_full_of_small
-- name    : GlobalTheory.Ex.Arch.exists_full_of_small
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:05:32.188495+00:00
-- url     : https://prove2.me/theorems/74611d42-041b-5665-9291-5cfe76c2158f
-- title:
--   Arch: exists full of small
-- statement:
--   The Arch construction uses the exists full of small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsThetaPointComplexDegenerationSmall.lean#L198-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsThetaPointComplexDegenerationSmall.lean#L198-L206

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_8e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ReframeSt
import Definitions.hex_39.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThEqClassicalThetaFunctionValues
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusProjPeriodZeroEqReal
import Definitions.hex_42.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumLocallyUniformlyOnTerm
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_9b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AnalyticDictionaryIsPointPeriodOrigin
import Definitions.hex_1a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PeriodConstantPartEqZeroInjective
import Definitions.hex_78.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CubNFrame
import Definitions.hex_bf.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TxStOfPtSt
import Definitions.hex_62.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSumAppellHumbert
import Definitions.hex_ca.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValIso
import Definitions.hex_64.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullEndo
import Definitions.hex_fc.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_VFEqGenValMul
import Definitions.hex_14.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymPmaps
import Definitions.hex_32.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_StalkUnitsSymmGm
import Definitions.hex_d6.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DifferentiableQuot
import Definitions.hex_9e.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValIsoChart
import Definitions.hex_f6.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FibLieOfLaws
import Definitions.hex_38.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_VFCorr
import Definitions.hex_54.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CmFieldHostElementAddConjEqOne
import Definitions.hex_86.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLogFrame
import Definitions.hex_17.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPtNsmul
import Definitions.hex_76.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TraceEqSumFinrank
import Definitions.hex_78.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TripleStOfLaws
import Definitions.hex_e1.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_Reframe
import Definitions.hex_c0.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ObjStOfTripleReframe
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValues
import Definitions.hex_1d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamiliesValuesCorrespond
import Definitions.hex_8c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionPairingValuesOfFamiliesValues
import Definitions.hex_3a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaPointComplexDegenerationSmall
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
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Arch
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.Ex.Arch.exists_full_of_small : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → AllD fun {_} _ _ _ {H} D => ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra (FractionRing R) ℂ] (A : ArcF D R ℂ), A.ρ = H.rt0 → ∀ (k : ℕ) (β : A.N.Form k), A.Bal β → ∀ (m : ℕ) (hm : m ^ 2 ∣ k), Odd m → ∃ ε : ℝ, 0 < ε ∧ ∀ u : ℂˣ, ‖(u : ℂ)‖ < ε → (∀ x, Summable fun χ => ‖(A.N.twist β u).txT m (A.N.twQ β u hm (A.q _ x)) χ‖) ∧ ∃ o : Full D ℂ, o.ρ = H.rt0 ∧ o.I.ζ (m ^ 2) = A.I.ζ (m ^ 2) ∧ o.Theta m fun x => (A.N.twist β u).tx m (A.N.twQ β u hm (A.q _ x)) := by sorry
