-- Prove2me | Theorems.hex_87.hex_43.Thm_GlobalTheory_HilbertThetaSeries_DConst_norm_norm_eq_one
-- name    : GlobalTheory.HilbertThetaSeries.DConst.norm_norm_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T14:36:38.419382+00:00
-- url     : https://prove2.me/theorems/87434fc3-ea2d-5469-b4b9-9337c5b3e4a0
-- title:
--   DConst: norm norm eq one
-- statement:
--   The DConst construction uses the norm norm eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/WeilIndexConstantCongruentOneModPrime.lean#L85-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/WeilIndexConstantCongruentOneModPrime.lean#L85-L113

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_5c.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_IsDelNeZeroCoprimeDenominatorsDifferentGenerator
import Definitions.hex_36.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_WeilIndexConstantCongruentOneModPrime
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm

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
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.DConst
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.HilbertThetaSeries.DConst.norm_norm_eq_one {p : ℕ} [Fact p.Prime] (x : F) (hx : PUnit p x) :
    ‖((Algebra.norm ℚ x : ℚ) : ℚ_[p])‖ = 1 := by sorry
