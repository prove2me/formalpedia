-- Prove2me | Theorems.hex_bf.hex_ad.Thm_GlobalTheory_HilbertThetaSeries_GaussSumOrbitFiniteness_tp_mul
-- name    : GlobalTheory.HilbertThetaSeries.GaussSumOrbitFiniteness.tp_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T17:42:20.073362+00:00
-- url     : https://prove2.me/theorems/bfad03c2-1bd6-5fd0-8fd9-766a53c6b1d3
-- title:
--   Gauss Sum Orbit Finiteness: tp mul
-- statement:
--   The Gauss Sum Orbit Finiteness construction uses the tp mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/HilbertSeedOrbitFiniteAndCongruence.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/HilbertSeedOrbitFiniteAndCongruence.lean#L51-L52

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_45.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_SlashAddSmulPow
import Definitions.hex_29.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertSlashUnnormalizedConstMul
import Definitions.hex_47.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertSlashRationalMatrixProperties
import Definitions.hex_11.hex_52.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_StabilizerEqScalarMulCongruenceMulFinset
import Definitions.hex_20.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsInGScalarMulAndAbsNormDetMulAbsFEq
import Definitions.hex_4e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertQExpPadicBoundAlgebraProperties
import Definitions.hex_a8.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertSeedOrbitFiniteAndCongruence
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e0.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_scalar
import Theorems.hex_f8.hex_18.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_scalar
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_ec.hex_bc.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_WeilData_scalar
import Theorems.hex_99.hex_48.Thm_GlobalTheory_HilbertThetaSeries_CmpP_tp_mul
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
import Theorems.hex_f4.hex_c9.Thm_PI_QmIndepW_scalar
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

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
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.GaussSumOrbitFiniteness
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "S" => Matrix.GeneralLinearGroup.scalar (Fin 2)

theorem GlobalTheory.HilbertThetaSeries.GaussSumOrbitFiniteness.tp_mul {a b : F} (ha : TP a) (hb : TP b) : TP (a * b) := by sorry
