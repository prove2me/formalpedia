-- Prove2me | Theorems.hex_ab.hex_06.Thm_Formalism_L2_KerInert_ModelP_change
-- name    : Formalism.L2.KerInert.ModelP.change
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T18:16:47.91769+00:00
-- url     : https://prove2.me/theorems/ab0678cf-0f3d-50e5-bca9-017943cf3863
-- title:
--   Model P: change
-- statement:
--   The Model P construction uses the change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GenusOneWittExistsOf.lean#L528-L695
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GenusOneWittExistsOf.lean#L528-L695

import Mathlib
import Definitions.hex_d6.hex_2d.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementModel
import Definitions.hex_6c.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_GenusOneModelExistsLattice
import Definitions.hex_6d.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FormalExponentialAgree
import Definitions.hex_b1.hex_41.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowTwoTorsionWp
import Definitions.hex_b1.hex_05.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_Points
import Definitions.hex_2a.hex_6e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveEndoAll
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Definitions.hex_12.hex_bf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FormalGroupLawFirstHalfHolds
import Definitions.hex_b3.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupCommon_ExpLog
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GenusOneWittExistsOf
import Theorems.hex_48.hex_f9.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_add
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_e6.hex_18.Thm_Formalism_FG_InvIntVAux_Low_add
import Theorems.hex_68.hex_8a.Thm_Formalism_LT_InvIntP_Low_add
import Theorems.hex_e8.hex_c0.Thm_PI_ExpIntWProof_Key_Fx_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.ModelP
open NumberField Formalism.BasicNotions Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric Formalism.L2.Th1.A
variable {p : ℕ} [Fact p.Prime]

theorem Formalism.L2.KerInert.ModelP.change (h5 : 5 ≤ p) (g g' : G1 p) (hOk : g.Ok) (hOk' : g'.Ok) (hl : g'.lam = g.lam) (hL : g'.abelian₂ = g.abelian₂)
    (hE1 : constantCoeff (ePhi1 g.lam g.abelian₂ g.C g.wq) = 1)
    (hE1' : constantCoeff (ePhi1 g'.lam g'.abelian₂ g'.C g'.wq) = 1) :
    ∃ φ : PowerSeries ℂ_[p], constantCoeff φ = 0 ∧ IntegralMv (φ : MvPowerSeries Unit ℂ_[p]) ∧
      (∀ (σ : Type) (y : MvPowerSeries σ ℂ_[p]), MvPowerSeries.constantCoeff y = 0 → ∀ c : ℂ_[p],
          PowerSeries.subst (g.mulBy c y) φ = g'.mulBy c (PowerSeries.subst y φ)) ∧
      (∀ (σ : Type) (a b : MvPowerSeries σ ℂ_[p]), MvPowerSeries.constantCoeff a = 0 →
          MvPowerSeries.constantCoeff b = 0 →
          PowerSeries.subst (g.add a b) φ = g'.add (PowerSeries.subst a φ) (PowerSeries.subst b φ)) ∧
      ∃ h : PowerSeries ℂ_[p], constantCoeff h = 0 ∧ IntegralMv (expMv (h : MvPowerSeries Unit ℂ_[p])) ∧
        PowerSeries.subst φ g'.ph = g.ph + h := by sorry
