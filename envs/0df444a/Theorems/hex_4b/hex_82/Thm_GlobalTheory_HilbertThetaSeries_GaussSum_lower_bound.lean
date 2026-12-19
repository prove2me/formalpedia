-- Prove2me | Theorems.hex_4b.hex_82.Thm_GlobalTheory_HilbertThetaSeries_GaussSum_lower_bound
-- name    : GlobalTheory.HilbertThetaSeries.GaussSum.lower_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T16:24:30.360842+00:00
-- url     : https://prove2.me/theorems/4b82cc77-a579-539b-84a5-a3637fafe924
-- title:
--   Gauss Sum: lower bound
-- statement:
--   The Gauss Sum construction uses the lower bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/GaussSumBound.lean#L227-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/GaussSumBound.lean#L227-L246

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_d7.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPosGramQuadFormTotallyPositiveProperness
import Definitions.hex_a7.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_GaussSumBound
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_00.hex_cd.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_lower_bound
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
noncomputable section
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.GaussSum
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] [DecidableEq κ]
variable [IsTotallyReal F]

theorem GlobalTheory.HilbertThetaSeries.GaussSum.lower_bound (G : Matrix κ κ ℤ) (hG : EvenPos G) (a : F) (ha : a ≠ 0) :
    ∃ β : ℝ, 0 < β ∧ ∀ m : κ × Module.Free.ChooseBasisIndex ℤ (𝓞 F) → ℤ,
      β * ∑ p, (m p : ℝ) ^ 2 ≤ ∑ v, reAt v (QF G fun i => a * ∑ j, m (i, j) • integralBasis F j) := by sorry
