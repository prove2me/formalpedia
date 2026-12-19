-- Prove2me | Theorems.hex_65.hex_1c.Thm_GlobalTheory_HilbertThetaSeries_DConst_norm_intCast_eq_natAbs
-- name    : GlobalTheory.HilbertThetaSeries.DConst.norm_intCast_eq_natAbs
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T14:35:17.788146+00:00
-- url     : https://prove2.me/theorems/651cf721-d17d-5224-8b79-477e0a4f16f7
-- title:
--   DConst: norm int Cast eq nat Abs
-- statement:
--   The DConst construction uses the norm int Cast eq nat Abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/WeilIndexConstantCongruentOneModPrime.lean#L73-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/WeilIndexConstantCongruentOneModPrime.lean#L73-L83

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_5c.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_IsDelNeZeroCoprimeDenominatorsDifferentGenerator
import Definitions.hex_36.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_WeilIndexConstantCongruentOneModPrime
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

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

theorem GlobalTheory.HilbertThetaSeries.DConst.norm_intCast_eq_natAbs {p : ℕ} [Fact p.Prime] (z : ℤ) :
    ‖((z : ℚ) : ℚ_[p])‖ = ‖((z.natAbs : ℚ) : ℚ_[p])‖ := by sorry
