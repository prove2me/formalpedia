-- Prove2me | Theorems.hex_be.hex_1f.Thm_Formalism_L2_KerInert_MModelS_model_series_algebraic
-- name    : Formalism.L2.KerInert.MModelS.model_series_algebraic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:23:53.759712+00:00
-- url     : https://prove2.me/theorems/be1f1379-9bec-5b45-b691-47da2cd52c5c
-- title:
--   MModel S: model series algebraic
-- statement:
--   The MModel S construction uses the model series algebraic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMModelS.lean#L252-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMModelS.lean#L252-L253

import Definitions.hex_a8.hex_5a.Def_Formalism_LocalToGlobal_InertKernelTheory_OneCopyTh1S
import Definitions.hex_b3.hex_2c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMModel
import Definitions.hex_b4.hex_e8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SigmaAlg
import Definitions.hex_02.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_LatticeOnly
import Definitions.hex_0a.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMModelS
import Theorems.hex_42.hex_28.Thm_Formalism_L2_KerInert_MModel_X_mul_shift
import Theorems.hex_07.hex_04.Thm_Formalism_L2_KerInert_MModel_param
import Theorems.hex_dc.hex_f3.Thm_Formalism_L2_KerInert_MModel_scaleVC_smul
import Theorems.hex_2f.hex_ae.Thm_Formalism_L2_KerInert_MModel_sig_at
import Theorems.hex_88.hex_ae.Thm_Formalism_L2_KerInert_ModelP_X_mul_shift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MModelS
open PowerSeries
open Formalism.L2.Th1.A (shortW logSer expSer wpReg)
open Formalism.L2.KerInert.MModel (scaleVC scaleVC_smul param sig_at X_mul_shift)
variable {p : ℕ} [Fact p.Prime]

theorem Formalism.L2.KerInert.MModelS.model_series_algebraic : Formalism.L2.KerInert.ModelTieS := by sorry
