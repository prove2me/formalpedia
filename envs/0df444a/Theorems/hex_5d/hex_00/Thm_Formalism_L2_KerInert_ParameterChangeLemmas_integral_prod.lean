-- Prove2me | Theorems.hex_5d.hex_00.Thm_Formalism_L2_KerInert_ParameterChangeLemmas_integral_prod
-- name    : Formalism.L2.KerInert.ParameterChangeLemmas.integral_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:31:51.28316+00:00
-- url     : https://prove2.me/theorems/5d00ea47-6113-54ff-8323-237245a4111a
-- title:
--   Parameter Change Lemmas: integral prod
-- statement:
--   The Parameter Change Lemmas construction uses the integral prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMRead.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMRead.lean#L30-L36

import Definitions.hex_ed.hex_76.Def_Formalism_LocalToGlobal_InertKernelTheory_OneCopyTh1
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_b3.hex_74.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMRead
import Theorems.hex_72.hex_c3.Thm_Formalism_FG_CongrVAux_integral_prod
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem Formalism.L2.KerInert.ParameterChangeLemmas.integral_prod {σ ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ ℂ_[p])
    (hf : ∀ i ∈ s, IntegralMv (f i)) : IntegralMv (∏ i ∈ s, f i) := by sorry
