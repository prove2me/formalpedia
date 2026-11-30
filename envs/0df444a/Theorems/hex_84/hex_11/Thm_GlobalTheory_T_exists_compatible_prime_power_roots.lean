-- Prove2me | Theorems.hex_84.hex_11.Thm_GlobalTheory_T_exists_compatible_prime_power_roots
-- name    : GlobalTheory.T.exists_compatible_prime_power_roots
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T23:04:55.359505+00:00
-- url     : https://prove2.me/theorems/8411db3e-ccbd-5e85-ad9f-2c50fd11c898
-- title:
--   T: exists compatible prime power roots
-- statement:
--   The T construction uses the exists compatible prime power roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompatiblePrimePowerRoots.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompatiblePrimePowerRoots.lean#L9-L10

import Mathlib
import Definitions.hex_e1.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusPointOverFractionField
import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_74.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompatiblePrimePowerRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_compatible_prime_power_roots : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharZero k], ∃ ζ : ℕ → kˣ, (∀ r, IsPrimitiveRoot (ζ r) (p ^ r)) ∧ ∀ r, ζ (r + 1) ^ p = ζ r := by sorry
