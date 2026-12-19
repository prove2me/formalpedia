-- Prove2me | Theorems.hex_78.hex_3e.Thm_GlobalTheory_HilbertThetaSeries_GoodInv_val_nat
-- name    : GlobalTheory.HilbertThetaSeries.GoodInv.val_nat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T16:25:55.977867+00:00
-- url     : https://prove2.me/theorems/783ec429-d168-5a2e-9dce-d470b091a0ed
-- title:
--   Good Inv: val nat
-- statement:
--   The Good Inv construction uses the val nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/IntegralTestFunctionFiniteFourierTransformOfOddP.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/IntegralTestFunctionFiniteFourierTransformOfOddP.lean#L29-L36

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_2d.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_IntMatrixIsometryPrimeOrderLatticeStability
import Definitions.hex_36.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_WeilIndexConstantCongruentOneModPrime
import Definitions.hex_5c.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_IsDelNeZeroCoprimeDenominatorsDifferentGenerator
import Definitions.hex_e2.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_NormSumFreeOrbitsLeInvPrime
import Definitions.hex_8f.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPosGramFormIntegralLatticeProperties
import Definitions.hex_ef.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_DualLatticeIndexEqDiscrPowMulDetPow
import Definitions.hex_76.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_IntegralTestFunctionFiniteFourierTransformOfOddP
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_db.hex_76.Thm_GlobalTheory_BXOf_val_nat
import Theorems.hex_fc.hex_9e.Thm_GlobalTheory_HilbertThetaSeries_DenP_val_nat
import Theorems.hex_f8.hex_78.Thm_GlobalTheory_NormSum_RepAt_val_nat
import Theorems.hex_e8.hex_d3.Thm_PI_UnitaryGroupMassFormula_ScXuExists_Gl_val_nat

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
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.GoodInv

theorem GlobalTheory.HilbertThetaSeries.GoodInv.val_nat {F : Type} [Field F] [NumberField F] {p n : ℕ} (h : n.Coprime p)
    (w : HeightOneSpectrum (𝓞 F)) (hw : ((p : ℕ) : 𝓞 F) ∈ w.asIdeal) : w.valuation F (n : F) = 1 := by sorry
