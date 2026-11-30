-- Prove2me | Theorems.hex_b5.hex_76.Thm_GlobalTheory_PrismModel_isIntegers_padicComplex
-- name    : GlobalTheory.PrismModel.isIntegers_padicComplex
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:23:57.633524+00:00
-- url     : https://prove2.me/theorems/b57696a2-b73c-5f98-9e08-8a80b82e792d
-- title:
--   Prism Model: is Integers padic Complex
-- statement:
--   The Prism Model construction uses the is Integers padic Complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsCobOneOfIntegral.lean#L62-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsCobOneOfIntegral.lean#L62-L70

import Mathlib
import Definitions.hex_b0.hex_98.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonneAt_6d5b8d090c035a09
import Definitions.hex_0c.hex_90.Def_ReciprocityTheory_DualLattices_ExistsPrimitiveRoot
import Definitions.hex_eb.hex_a8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCobOneOfIntegral_e8a0983066bf6169
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector Ideal TensorProduct Coalgebra
open GlobalTheory GlobalTheory.PrismModel
open GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published

theorem GlobalTheory.PrismModel.isIntegers_padicComplex (p : ℕ) [Fact p.Prime] : IsIntegers 𝓞_ℂ_[p] ℂ_[p] := by sorry
