-- Prove2me | Theorems.hex_69.hex_57.Thm_GlobalTheory_AmpNormal_one_side
-- name    : GlobalTheory.AmpNormal.one_side
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:58:47.186363+00:00
-- url     : https://prove2.me/theorems/695726c8-734b-577e-ba8e-ddb8442a85df
-- title:
--   Amp Normal: one side
-- statement:
--   The Amp Normal construction uses the one side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselPeriodPositivity.lean#L47-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselPeriodPositivity.lean#L47-L125

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_f7.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GapCoefficientDerivativeBound
import Definitions.hex_15.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselFunctionalSideGrowth
import Definitions.hex_ce.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapExistsFunctional
import Definitions.hex_7c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_0c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HaarEqSmul
import Definitions.hex_9c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuotientMeasureAeMemAndMeasurableBesselModel
import Definitions.hex_02.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapDimensionFormula
import Definitions.hex_2e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsKFinNeZeroOfCwCont
import Definitions.hex_32.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapParamOfIsHCTypeW
import Definitions.hex_5a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryTorusScaleBesselCharacter
import Definitions.hex_aa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TorusNormaliserBessel
import Definitions.hex_33.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSeriesBesselGapStatement
import Definitions.hex_88.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieIsHaarOnUnipotentRadicalStatement
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_43.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LowerSmoothStability_ExistsFinStableOfMemSSup
import Definitions.hex_9a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselPeriodPositivity
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_4d.hex_cc.Thm_PI_QnCovHat2W_one_side
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp GlobalTheory.Amp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.AmpNormal

theorem GlobalTheory.AmpNormal.one_side (hH : Hyps) {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {mu : Fin (2 * r + k + 1) → ℝ} {h : ℝ}
    (R : Rep k r) {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
    [FiniteDimensional ℂ Wp] {z : Fin (2 * r + k + 1) → ℂ} {π : MatKR k r → (Wp →L[ℂ] Wp)} {u : ℕ → ℝ} {c : ℂ}
    {μW μN μG νq : Measure (Mt k r)} {B l : R.H → Wp} {w : R.H} {dd m : ℝ}
    (hds : R.IsDS ε mu) (hgap : GapAtLeast ε mu h) (hok : Formalism.FourierDecayAlt.ThreeDimData.GapOK k r h)
    (hS : SideG k r z π u μW μN μG νq) (hc : c ≠ 0)
    (hB : PI.BesselMapUniq.IsBesselMapSm (k := k) (r := r) z (psi k r z c) R.σ π B)
    (hl : PI.BesselMapUniq.IsBesselMapSm (k := k) (r := r) z (psi k r z c) R.σ π l)
    (hbe : ∀ x ∈ R.sm, ∀ v ∈ R.TK, Formalism.FourierDecayAlt.ThreeDimData.be z c π R.σ μW μN x v = (innerSL ℂ (l v)).smulRight (l x))
    (hw : R.KFin w) (hm : 0 < m)
    (hmass : PI.BesselPeriodGGP.l2SG νq (fun g => B (R.σ g w)) = ENNReal.ofReal m)
    (hd0 : 0 < dd) (hdd : ∀ w, w ≠ 0 → PI.BesselPeriodGGP.fdegH μG R.σ w = dd) :
    (∃ v, R.KFin v ∧ l v ≠ 0) ∧ ∃ β : ℂ, (∀ v ∈ R.sm, B v = β • l v) ∧ m * dd = ‖β‖ ^ 2 * ‖w‖ ^ 2 := by sorry
