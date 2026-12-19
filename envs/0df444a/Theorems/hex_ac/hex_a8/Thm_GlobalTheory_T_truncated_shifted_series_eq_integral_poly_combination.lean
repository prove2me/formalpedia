-- Prove2me | Theorems.hex_ac.hex_a8.Thm_GlobalTheory_T_truncated_shifted_series_eq_integral_poly_combination
-- name    : GlobalTheory.T.truncated_shifted_series_eq_integral_poly_combination
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T16:06:29.048492+00:00
-- url     : https://prove2.me/theorems/aca803ee-ffa8-5be4-8c46-789760a45e67
-- title:
--   T: truncated shifted series eq integral poly combination
-- statement:
--   The T construction uses the truncated shifted series eq integral poly combination property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TruncatedShiftedSeriesEqIntegralPolyCombinationStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TruncatedShiftedSeriesEqIntegralPolyCombinationStatement.lean#L7-L8

import Mathlib
import Definitions.hex_78.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TruncatedShiftedSeriesEqIntegralPolyCombination
import Definitions.hex_5b.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ChSumSubCMul
import Definitions.hex_0e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSubOnePowThreeLe
import Definitions.hex_78.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TruncatedShiftedSeriesEqIntegralPolyCombinationStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ PowerSeries GlobalTheory.KZ.Cmp
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.truncated_shifted_series_eq_integral_poly_combination : ∀ (l : ℕ) [Fact l.Prime] (c : Coef l) (F : PowerSeries (Qbar l)) (N : ℕ), (∀ n, F.coeff n ∈ c.O) → ∃ a : ℕ → Qbar l, (∀ j, a j ∈ c.O) ∧ ∀ z : Qbar l, tval F N z = ∑ j ∈ Finset.range N, a j * z ^ j := by sorry
