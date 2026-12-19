-- Prove2me | Theorems.hex_cb.hex_96.Thm_GlobalTheory_HilbertThetaSeries_LiftGrowth_det_ne_zero
-- name    : GlobalTheory.HilbertThetaSeries.LiftGrowth.det_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T15:27:33.465713+00:00
-- url     : https://prove2.me/theorems/cb966442-f8f2-5997-b53c-c3f109cc3290
-- title:
--   Lift Growth: det ne zero
-- statement:
--   The Lift Growth construction uses the det ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/AdelicLiftHasModerateGrowth.lean#L160-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/AdelicLiftHasModerateGrowth.lean#L160-L162

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_29.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertSlashUnnormalizedConstMul
import Definitions.hex_fb.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_RationalGL2InfiniteFiniteFactor
import Definitions.hex_58.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_AdelicLiftHasModerateGrowth
import Theorems.hex_ad.hex_dd.Thm_Formalism_DivisionValues_RationalHermitianForm_det_ne_zero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_75.hex_c7.Thm_Formalism_L2_Th1_F_PeriodAreaSignLemmas_det_ne_zero
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_59.hex_b4.Thm_GlobalTheory_LowDet_det_ne_zero
import Theorems.hex_9d.hex_34.Thm_GlobalTheory_NewPrime_det_ne_zero
import Theorems.hex_7d.hex_4a.Thm_GlobalTheory_RiemannRel_det_ne_zero
import Theorems.hex_56.hex_ea.Thm_GlobalTheory_SimAlg_det_ne_zero
import Theorems.hex_82.hex_c9.Thm_GlobalTheory_SimilLocal_det_ne_zero
import Theorems.hex_55.hex_51.Thm_ReciprocityTheory_ChartRestriction_DS_S7_InhabA_det_ne_zero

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
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.LiftGrowth
open UpperHalfPlane hiding I
open GlobalTheory.HilbertThetaSeries.SlashCocycle
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.HilbertThetaSeries.LiftGrowth.det_ne_zero (v : InfinitePlace F) (h : GL (Fin 2) (InfinitePlace F → ℝ)) :
    (h : Matrix (Fin 2) (Fin 2) (InfinitePlace F → ℝ)).det v ≠ 0 := by sorry
