-- Prove2me | Theorems.hex_6e.hex_00.Thm_GlobalTheory_T_thetaSeries_holomorphic_qExpansion_of_bounded_coeff
-- name    : GlobalTheory.T.thetaSeries_holomorphic_qExpansion_of_bounded_coeff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T17:06:24.095943+00:00
-- url     : https://prove2.me/theorems/6e0059f4-1a0b-5988-8ee9-c435211913a8
-- title:
--   T: theta Series holomorphic q Expansion of bounded coeff
-- statement:
--   The T construction uses the theta Series holomorphic q Expansion of bounded coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ThetaSeriesHolomorphicQExpansionOfBoundedCoeff.lean#L100-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ThetaSeriesHolomorphicQExpansionOfBoundedCoeff.lean#L100-L101

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_eb.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EzOfComplex
import Definitions.hex_8f.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPosGramFormIntegralLatticeProperties
import Definitions.hex_d7.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPosGramQuadFormTotallyPositiveProperness
import Definitions.hex_a7.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_GaussSumBound
import Definitions.hex_1a.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ThetaSeriesHolomorphicQExpansionOfBoundedCoeff
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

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

theorem GlobalTheory.T.thetaSeries_holomorphic_qExpansion_of_bounded_coeff : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (κ : Type) [Fintype κ] [DecidableEq κ] (G : Matrix κ κ ℤ), EvenPos G → ∀ (a : F) (Φ : (κ → F) → ℂ) (B : ℝ), (∀ x, Φ x ≠ 0 → x ∈ aL κ a) → (∀ x, ‖Φ x‖ ≤ B) → (∀ z, Summable fun x => Φ x * ez (QF G x) z) ∧ Hol (th G Φ) ∧ Gr (th G Φ) ∧ HasQ (th G Φ) (fun ξ => ∑ᶠ x ∈ {x : κ → F | x ∈ aL κ a ∧ QF G x = ξ}, Φ x) := by sorry
