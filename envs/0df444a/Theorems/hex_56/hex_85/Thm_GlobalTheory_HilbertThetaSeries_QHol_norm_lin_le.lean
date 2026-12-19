-- Prove2me | Theorems.hex_56.hex_85.Thm_GlobalTheory_HilbertThetaSeries_QHol_norm_lin_le
-- name    : GlobalTheory.HilbertThetaSeries.QHol.norm_lin_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T15:03:42.335009+00:00
-- url     : https://prove2.me/theorems/568591cb-ffa2-5ca7-8f4a-764847437ed2
-- title:
--   QHol: norm lin le
-- statement:
--   The QHol construction uses the norm lin le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/EzOfComplex.lean#L23-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/EzOfComplex.lean#L23-L33

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_eb.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EzOfComplex
import Theorems.hex_e3.hex_d4.Thm_Formalism_ELL_FormalGroupPointsParam_sm
import Theorems.hex_7c.hex_a2.Thm_Formalism_FG_FormalGroupCoefficients_lin
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_41.hex_9e.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_lin
import Theorems.hex_b4.hex_7b.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_lin
import Theorems.hex_82.hex_9d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_lin
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_fb.hex_ef.Thm_GlobalTheory_RealWeil_Good_sm
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_fa.hex_27.Thm_MassDataMassesW_NLev_sm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.QHol
open UpperHalfPlane hiding I
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem GlobalTheory.HilbertThetaSeries.QHol.norm_lin_le (ξ : F) (h : ∀ v, 0 ≤ reAt v ξ) : ‖lin ξ‖ ≤ sm ξ := by sorry
