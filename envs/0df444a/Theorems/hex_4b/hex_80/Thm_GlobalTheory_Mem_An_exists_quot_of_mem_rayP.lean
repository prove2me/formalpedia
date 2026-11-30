-- Prove2me | Theorems.hex_4b.hex_80.Thm_GlobalTheory_Mem_An_exists_quot_of_mem_rayP
-- name    : GlobalTheory.Mem.An.exists_quot_of_mem_rayP
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:46:52.954136+00:00
-- url     : https://prove2.me/theorems/4b808569-0c20-5f1f-9aa8-9f147cb5075a
-- title:
--   An: exists quot of mem ray P
-- statement:
--   The An construction uses the exists quot of mem ray P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RayPrimesPrincipalGenerator.lean#L12-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RayPrimesPrincipalGenerator.lean#L12-L47

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_e9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayPrimesPrincipalGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.An

theorem GlobalTheory.Mem.An.exists_quot_of_mem_rayP {K : Type} [Field K] [NumberField K] (𝔮 : Ideal (𝓞 K))
    {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} (hI : I ∈ rayP 𝔮) :
    ∃ a b : 𝓞 K, a - 1 ∈ 𝔮 ∧ b - 1 ∈ 𝔮 ∧ b ≠ 0 ∧
      (I : FractionalIdeal (𝓞 K)⁰ K) * ((Ideal.span {b} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
        = ((Ideal.span {a} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by sorry
