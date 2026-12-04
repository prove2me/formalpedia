-- Prove2me | Theorems.hex_59.hex_aa.Thm_GlobalTheory_GalIntegral_bdd
-- name    : GlobalTheory.GalIntegral.bdd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:26:07.380903+00:00
-- url     : https://prove2.me/theorems/59aababa-4c15-5fdd-a27d-64dfdaa422cd
-- title:
--   Gal Integral: bdd
-- statement:
--   The Gal Integral construction uses the bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjIntegralGaloisRep.lean#L65-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjIntegralGaloisRep.lean#L65-L76

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_12.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjIntegralGaloisRep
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
variable {LL}
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {n : ℕ}

theorem GlobalTheory.GalIntegral.bdd [NumberField E] [IsAlgClosure E Ω] (r : G E Ω →* GL (Fin n) (PadicAlgCl l)) (hr : Continuous r) :
    ∃ B : ℝ, ∀ g i j, ‖(r g : Matrix (Fin n) (Fin n) (PadicAlgCl l)) i j‖ ≤ B := by sorry
