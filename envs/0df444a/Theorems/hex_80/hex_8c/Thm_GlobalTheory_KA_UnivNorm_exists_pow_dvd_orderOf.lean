-- Prove2me | Theorems.hex_80.hex_8c.Thm_GlobalTheory_KA_UnivNorm_exists_pow_dvd_orderOf
-- name    : GlobalTheory.KA.UnivNorm.exists_pow_dvd_orderOf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T13:02:26.574362+00:00
-- url     : https://prove2.me/theorems/808c8257-e124-5981-8d59-042b65956d42
-- title:
--   Univ Norm: exists pow dvd order Of
-- statement:
--   The Univ Norm construction uses the exists pow dvd order Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnivNormUnramOfOrderOf.lean#L319-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnivNormUnramOfOrderOf.lean#L319-L342

import Mathlib
import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_dc.hex_13.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalCohomologyVanishesTameInertiaNoFixed
import Definitions.hex_f4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemIntegersOfNormLeOne
import Definitions.hex_1d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnivNormUnramOfOrderOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.KA
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.KA GlobalTheory.KA.UnivNorm

theorem GlobalTheory.KA.UnivNorm.exists_pow_dvd_orderOf : ∀ (l : ℕ) [Fact l.Prime] (N : ℕ), 2 ≤ N → ∀ (u : ∀ r : ℕ, (ZMod (l ^ r))ˣ), (∀ r, ((u r : (ZMod (l ^ r))ˣ) : ZMod (l ^ r)) = (N : ZMod (l ^ r))) → ∀ k : ℕ, ∃ r, l ^ k ∣ orderOf (u r) := by sorry
