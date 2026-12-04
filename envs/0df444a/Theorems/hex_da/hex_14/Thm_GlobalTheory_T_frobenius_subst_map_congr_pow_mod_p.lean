-- Prove2me | Theorems.hex_da.hex_14.Thm_GlobalTheory_T_frobenius_subst_map_congr_pow_mod_p
-- name    : GlobalTheory.T.frobenius_subst_map_congr_pow_mod_p
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:44:38.83896+00:00
-- url     : https://prove2.me/theorems/da145b64-8628-585a-9a78-f88f231c6daa
-- title:
--   T: frobenius subst map congr pow mod p
-- statement:
--   The T construction uses the frobenius subst map congr pow mod p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusSubstMapCongrPowModPStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusSubstMapCongrPowModPStatement.lean#L7-L8

import Mathlib
import Definitions.hex_df.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusSubstMapCongrPowModP
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FormalExpMulFormalExpNeg
import Definitions.hex_33.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusSubstMapCongrPowModPStatement
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.FormalCalc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.frobenius_subst_map_congr_pow_mod_p : ∀ (p : ℕ) [Fact p.Prime] (B : Type) [CommRing B] (σB : B →+* B), (∀ b, (p : B) ∣ σB b - b ^ p) → ∀ (d : ℕ) (g : MvPowerSeries (Fin d) B) (α : Fin d →₀ ℕ), (p : B) ∣ coeff α (subst (fun i => (X i : MvPowerSeries (Fin d) B) ^ p) (map σB g) - g ^ p) := by sorry
