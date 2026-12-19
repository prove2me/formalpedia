-- Prove2me | Theorems.hex_af.hex_0d.Thm_GlobalTheory_T_stabilizer_eq_scalar_mul_congruence_mul_finset
-- name    : GlobalTheory.T.stabilizer_eq_scalar_mul_congruence_mul_finset
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T16:30:11.097482+00:00
-- url     : https://prove2.me/theorems/af0dadaf-49c5-5a1a-b1f0-36062bf2638b
-- title:
--   T: stabilizer eq scalar mul congruence mul finset
-- statement:
--   The T construction uses the stabilizer eq scalar mul congruence mul finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/StabilizerEqScalarMulCongruenceMulFinset.lean#L161-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/StabilizerEqScalarMulCongruenceMulFinset.lean#L161-L162

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_e1.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_FiniteNarrowIdeleClassesAndUnitsModSquares
import Definitions.hex_62.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_MaximalCompactGL2FiniteAdeleCharacterization
import Definitions.hex_11.hex_52.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_StabilizerEqScalarMulCongruenceMulFinset
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e0.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_scalar
import Theorems.hex_f8.hex_18.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_scalar
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_ec.hex_bc.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_WeilData_scalar
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
import Theorems.hex_f4.hex_c9.Thm_PI_QmIndepW_scalar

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
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.stabilizer_eq_scalar_mul_congruence_mul_finset : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (g : GL (Fin 2) (Af F)) (N : ℕ), 0 < N → ∃ T : Finset (GL (Fin 2) F), (∀ τ ∈ T, Stab g τ) ∧ ∀ γ, Stab g γ → ∃ (η : Fˣ) (γ₀ : GL (Fin 2) F), ∃ τ ∈ T, InGam N γ₀ ∧ γ = Matrix.GeneralLinearGroup.scalar (Fin 2) η * γ₀ * τ := by sorry
