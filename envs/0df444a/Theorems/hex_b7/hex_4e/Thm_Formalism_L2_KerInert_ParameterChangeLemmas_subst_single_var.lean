-- Prove2me | Theorems.hex_b7.hex_4e.Thm_Formalism_L2_KerInert_ParameterChangeLemmas_subst_single_var
-- name    : Formalism.L2.KerInert.ParameterChangeLemmas.subst_single_var
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:30:40.549481+00:00
-- url     : https://prove2.me/theorems/b74ed1c3-b3b1-556d-b061-60d71dbaf76f
-- title:
--   Parameter Change Lemmas: subst single var
-- statement:
--   The Parameter Change Lemmas construction uses the subst single var property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMRead.lean#L38-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMRead.lean#L38-L47

import Definitions.hex_ed.hex_76.Def_Formalism_LocalToGlobal_InertKernelTheory_OneCopyTh1
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_b3.hex_74.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMRead
import Theorems.hex_4a.hex_76.Thm_Formalism_InvariantFactorPaths_G7_CoboundarySeries_subst_single_var
import Theorems.hex_6e.hex_2e.Thm_Formalism_InvariantFactorPaths_G7_FormalGroupLaws_subst_single_var
import Theorems.hex_ab.hex_f6.Thm_Formalism_InvariantFactorPaths_G7_FrobeniusSubstitution_subst_single_var
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_bb.hex_94.Thm_Formalism_L2_Th1_D_Pair_subst_single_var
import Theorems.hex_3d.hex_97.Thm_Formalism_L2_Th1_D_TorusDerivation_subst_single_var
import Theorems.hex_15.hex_dd.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_subst_single_var

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
open Formalism.L2.KerInert.ParameterChangeLemmas
open IntegralOrthonormalChange
variable {p : ℕ} [Fact p.Prime]

theorem Formalism.L2.KerInert.ParameterChangeLemmas.subst_single_var {σ τ : Type*} (S : σ → MvPowerSeries τ ℂ_[p]) (hS : MvPowerSeries.HasSubst S)
    (f : PowerSeries ℂ_[p]) (i : σ) :
    MvPowerSeries.subst S (PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries σ ℂ_[p]) f) =
      PowerSeries.subst (S i) f := by sorry
