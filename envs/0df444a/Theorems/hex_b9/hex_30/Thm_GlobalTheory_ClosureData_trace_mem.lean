-- Prove2me | Theorems.hex_b9.hex_30.Thm_GlobalTheory_ClosureData_trace_mem
-- name    : GlobalTheory.ClosureData.trace_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:06:42.964135+00:00
-- url     : https://prove2.me/theorems/b9307d3c-e53b-5c61-8f82-310fc70fd974
-- title:
--   Closure Data: trace mem
-- statement:
--   The Closure Data construction uses the trace mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralClosureZmodTorsorGenericFibreData.lean#L74-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralClosureZmodTorsorGenericFibreData.lean#L74-L86

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_31.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFreeOver
import Definitions.hex_74.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveTraceGaloisData
import Definitions.hex_fd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureOverGenericFibreHartogsStatement
import Definitions.hex_11.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulMemIntegralClosureOverGenericFibreStatement
import Definitions.hex_fc.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureZmodTorsorGenericFibreData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ClosureData
open GlobalTheory.LocAcyc GlobalTheory.KeyOriginNoeth
variable {A R D : Type} [CommRing A] [CommRing R] [Algebra A R] [CommRing D]
  [Algebra (GenFib A R) D]

theorem GlobalTheory.ClosureData.trace_mem (hIC : ∀ f : GenFib A R, IsIntegral R f → ∃ r : R, algebraMap R (GenFib A R) r = f)
    (hinj : Function.Injective (algebraMap (GenFib A R) D))
    (τ : D →ₗ[GenFib A R] GenFib A R) (q : ℕ) [NeZero q]
    (act : Multiplicative (ZMod q) →* (D ≃ₐ[GenFib A R] D))
    (hτ : ∀ d, algebraMap _ D (τ d) = ∑ g, act g d) {c : D} (hc : c ∈ closure A R D) :
    ∃ r : R, algebraMap R (GenFib A R) r = τ c := by sorry
