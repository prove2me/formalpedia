-- Prove2me | Theorems.hex_49.hex_e6.Thm_GlobalTheory_T_exists_nat_unramified_over_maximalRealSubfield
-- name    : GlobalTheory.T.exists_nat_unramified_over_maximalRealSubfield
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:07:04.50113+00:00
-- url     : https://prove2.me/theorems/49e6d6d5-5b3c-5b14-b15b-cdd93312ac5f
-- title:
--   T: exists nat unramified over maximal Real Subfield
-- statement:
--   The T construction uses the exists nat unramified over maximal Real Subfield property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsNatUnramifiedOverRealOfCmSubfieldStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsNatUnramifiedOverRealOfCmSubfieldStatement.lean#L9-L10

import Mathlib
import Definitions.hex_b4.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNatUnramifiedOverRealOfCmSubfield
import Mathlib
import Definitions.hex_74.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSqrtTotallyNegative
import Definitions.hex_97.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraMapMemMaximalRealSubfieldIff
import Definitions.hex_28.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnramifiedAdjoinSqrtOfNotMem
import Definitions.hex_a4.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNatUnramifiedOverRealOfCmSubfieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_nat_unramified_over_maximalRealSubfield : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], ∃ N : ℕ, N ≠ 0 ∧ ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] [Algebra E K] (w : HeightOneSpectrum (𝓞 K)), (N : 𝓞 K) ∉ w.asIdeal → Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield K)) w.asIdeal := by sorry
