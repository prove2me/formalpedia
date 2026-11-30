-- Prove2me | Theorems.hex_4f.hex_9e.Thm_GlobalTheory_EquidistJ_card_ext_mul_finrank
-- name    : GlobalTheory.EquidistJ.card_ext_mul_finrank
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:19:18.64438+00:00
-- url     : https://prove2.me/theorems/4f9e3509-cb55-59d2-a761-1a59526bee4f
-- title:
--   Equidist J: card ext mul finrank
-- statement:
--   The Equidist J construction uses the card ext mul finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EquidistributedIdealClassesOfHilbertClassFieldJ.lean#L14-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EquidistributedIdealClassesOfHilbertClassFieldJ.lean#L14-L45

import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Definitions.hex_f4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquidistributedIdealClassesOfHilbertClassFieldJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport
open GlobalTheory.ToricTransport (coordIn)
open scoped nonZeroDivisors
open GlobalTheory.Published
open scoped IntermediateField
noncomputable section
open GlobalTheory GlobalTheory.EquidistJ

theorem GlobalTheory.EquidistJ.card_ext_mul_finrank (L M : IntermediateField ℚ ℂ) (hML : M ≤ L) [FiniteDimensional ℚ L] (σ : ℂ ≃+* ℂ) :
    Nat.card {τ : L →+* ℂ // ∀ x : L, (x : ℂ) ∈ M → τ x = σ x} * Module.finrank ℚ M = Module.finrank ℚ L := by sorry
