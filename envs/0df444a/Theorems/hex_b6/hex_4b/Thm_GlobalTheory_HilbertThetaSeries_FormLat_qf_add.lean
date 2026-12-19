-- Prove2me | Theorems.hex_b6.hex_4b.Thm_GlobalTheory_HilbertThetaSeries_FormLat_qf_add
-- name    : GlobalTheory.HilbertThetaSeries.FormLat.qf_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T13:57:13.389315+00:00
-- url     : https://prove2.me/theorems/b64b4f31-c0d2-5b83-aee8-9dfda59f3272
-- title:
--   Form Lat: qf add
-- statement:
--   The Form Lat construction uses the qf add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/EvenPosGramFormIntegralLatticeProperties.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/EvenPosGramFormIntegralLatticeProperties.lean#L35-L40

import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Mathlib
import Definitions.hex_8f.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPosGramFormIntegralLatticeProperties
import Theorems.hex_e1.hex_84.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_qf_add
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_a3.hex_88.Thm_GlobalTheory_LocalQuad_FiveVar_qf_add
import Theorems.hex_03.hex_f7.Thm_GlobalTheory_WeilDown_qf_add
import Theorems.hex_e4.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_DVR_qf_add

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
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.FormLat
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] [DecidableEq κ]

theorem GlobalTheory.HilbertThetaSeries.FormLat.qf_add {G : Matrix κ κ ℤ} (hG : Gᵀ = G) (x y : κ → F) : QF G (x + y) = QF G x + BF G x y + QF G y := by sorry
