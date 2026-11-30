-- Prove2me | Theorems.hex_88.hex_f8.Thm_GlobalTheory_EtC_free_sec_lin_sum
-- name    : GlobalTheory.EtC.free_sec_lin_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:37:59.012818+00:00
-- url     : https://prove2.me/theorems/88f8c06b-d267-415f-be84-8b4ef43f990d
-- title:
--   Et C: free sec lin sum
-- statement:
--   The Et C construction uses the free sec lin sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeEtaleSheafSectionLocallyFiniteCombination.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeEtaleSheafSectionLocallyFiniteCombination.lean#L14-L21

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_21.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleToSheafifyLocallyBijectiveAndLiftStatement
import Definitions.hex_80.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeEtaleSheafSectionLocallyFiniteCombination
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.free_sec_lin_sum {S X M : Type*} [Semiring S] [AddCommMonoid M] [Module S M]
    (φ : (X →₀ S) →ₗ[S] M) (x : X →₀ S) :
    (x.sum fun a r => r • φ (Finsupp.single a 1)) = φ x := by sorry
