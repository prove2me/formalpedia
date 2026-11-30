-- Prove2me | Theorems.hex_70.hex_05.Thm_GlobalTheory_KeyOriginBaseChangeCons_exists_mul_mem_span_X
-- name    : GlobalTheory.KeyOriginBaseChangeCons.exists_mul_mem_span_X
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:06:47.273139+00:00
-- url     : https://prove2.me/theorems/700573b9-06c8-5c6f-a2e7-c56eaa0890f6
-- title:
--   Key Origin Base Change Cons: exists mul mem span X
-- statement:
--   The Key Origin Base Change Cons construction uses the exists mul mem span X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBaseChangeRetract.lean#L89-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBaseChangeRetract.lean#L89-L140

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointAtZero
import Definitions.hex_de.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomExtTensorAlt
import Definitions.hex_00.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseChangeRetract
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
open GlobalTheory GlobalTheory.KeyOriginBaseChangeCons

theorem GlobalTheory.KeyOriginBaseChangeCons.exists_mul_mem_span_X {A EA : Type} [CommRing A] [IsNoetherianRing A] [CommRing EA]
    [Algebra (Polynomial A) EA] [Algebra.Etale (Polynomial A) EA] (QA : Ideal EA) [QA.IsPrime]
    (ρ : Localization.AtPrime QA →+* A)
    (hker : RingHom.ker ρ = Ideal.span {algebraMap (Polynomial A) (Localization.AtPrime QA) X}) :
    ∃ s ∉ QA, ∀ e : EA, ρ (algebraMap EA (Localization.AtPrime QA) e) = 0 →
      s * e ∈ Ideal.span {algebraMap (Polynomial A) EA X} := by sorry
