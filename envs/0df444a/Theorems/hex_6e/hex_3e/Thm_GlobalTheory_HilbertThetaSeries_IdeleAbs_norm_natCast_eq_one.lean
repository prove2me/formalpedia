-- Prove2me | Theorems.hex_6e.hex_3e.Thm_GlobalTheory_HilbertThetaSeries_IdeleAbs_norm_natCast_eq_one
-- name    : GlobalTheory.HilbertThetaSeries.IdeleAbs.norm_natCast_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T13:53:05.885767+00:00
-- url     : https://prove2.me/theorems/6e3e9278-3835-52d2-aeff-7386a2c62652
-- title:
--   Idele Abs: norm nat Cast eq one
-- statement:
--   The Idele Abs construction uses the norm nat Cast eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/NotDvdAbsNormOfNotMem.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/NotDvdAbsNormOfNotMem.lean#L26-L28

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_d1.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_NotDvdAbsNormOfNotMem
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_5e.hex_21.Thm_GlobalTheory_HeckeVal_norm_natCast_eq_one
import Theorems.hex_61.hex_ba.Thm_GlobalTheory_LocalData_norm_natCast_eq_one
import Theorems.hex_61.hex_43.Thm_P2M_PI_PolydiscIntegrality__norm_natCast_eq_one_3f360323e265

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
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.IdeleAbs

theorem GlobalTheory.HilbertThetaSeries.IdeleAbs.norm_natCast_eq_one (p : ℕ) [Fact p.Prime] (N : ℕ) (h : ¬ p ∣ N) : ‖((N : ℚ) : ℚ_[p])‖ = 1 := by sorry
