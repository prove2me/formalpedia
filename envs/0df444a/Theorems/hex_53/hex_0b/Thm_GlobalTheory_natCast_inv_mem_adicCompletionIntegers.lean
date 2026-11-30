-- Prove2me | Theorems.hex_53.hex_0b.Thm_GlobalTheory_natCast_inv_mem_adicCompletionIntegers
-- name    : GlobalTheory.natCast_inv_mem_adicCompletionIntegers
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T22:37:37.699741+00:00
-- url     : https://prove2.me/theorems/530b659e-de6e-53fb-802f-01992acde2df
-- title:
--   Global Theory: nat Cast inv mem adic Completion Integers
-- statement:
--   The Global Theory construction uses the nat Cast inv mem adic Completion Integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocLEqIntVOfDvdUnit.lean#L9-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocLEqIntVOfDvdUnit.lean#L9-L23

import Mathlib
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_62.hex_ff.Def_Formalism_LocalRingCardinality_DataLevel
import Definitions.hex_a1.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocLEqIntVOfDvdUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.natCast_inv_mem_adicCompletionIntegers {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (T : ℕ) (hT : (T : 𝓞 F) ∉ v.asIdeal) :
    ((T : v.adicCompletion F) ≠ 0) ∧ (T : v.adicCompletion F)⁻¹ ∈ v.adicCompletionIntegers F := by sorry
