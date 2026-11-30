-- Prove2me | Theorems.hex_78.hex_78.Thm_GlobalTheory_T_exists_dividedPowers_dividedPowerPolyAlgebra_augIdeal
-- name    : GlobalTheory.T.exists_dividedPowers_dividedPowerPolyAlgebra_augIdeal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:28:24.518583+00:00
-- url     : https://prove2.me/theorems/7878dfdc-a926-53e9-8456-ac1c6b3896c5
-- title:
--   T: exists divided Powers divided Power Poly Algebra aug Ideal
-- statement:
--   The T construction uses the exists divided Powers divided Power Poly Algebra aug Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDividedPowersDividedPowerPolyAlgebraAugIdeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDividedPowersDividedPowerPolyAlgebraAugIdeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f0.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersDividedPowerPolyAlgebraAugIde
import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_df.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersDividedPowerPolyAlgebraAugIdeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_dividedPowers_dividedPowerPolyAlgebra_augIdeal : ∀ (B : Type) [CommRing B] (Q : PDPoly B), ∃ η : DividedPowers Q.aug, ∀ n : ℕ, η.dpow n (Q.e 1) = Q.e n := by sorry
