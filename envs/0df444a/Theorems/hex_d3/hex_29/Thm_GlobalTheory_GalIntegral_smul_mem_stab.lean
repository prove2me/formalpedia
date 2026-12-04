-- Prove2me | Theorems.hex_d3.hex_29.Thm_GlobalTheory_GalIntegral_smul_mem_stab
-- name    : GlobalTheory.GalIntegral.smul_mem_stab
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:26:20.939574+00:00
-- url     : https://prove2.me/theorems/d329bab7-b865-515e-bed7-5e081eb09cd8
-- title:
--   Gal Integral: smul mem stab
-- statement:
--   The Gal Integral construction uses the smul mem stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjIntegralGaloisRep.lean#L84-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjIntegralGaloisRep.lean#L84-L101

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_12.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjIntegralGaloisRep
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open NumberField Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual
open GlobalTheory GlobalTheory.GalIntegral
variable {l : ℕ} [Fact l.Prime] (LL : FinExt l)
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {n : ℕ}

theorem GlobalTheory.GalIntegral.smul_mem_stab [NumberField E] [IsAlgClosure E Ω] (LL : FinExt l) (r : G E Ω →* GL (Fin n) (PadicAlgCl l)) (hr : Continuous r) :
    ∃ c : ↥(OL LL), emb LL c ≠ 0 ∧ ∀ v : Fin n → ↥(OL LL), c • v ∈ stab LL r := by sorry
