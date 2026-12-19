-- Prove2me | Theorems.hex_c1.hex_5d.Thm_GlobalTheory_RecOne_mem_cycAlg_iff
-- name    : GlobalTheory.RecOne.mem_cycAlg_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T17:00:35.583301+00:00
-- url     : https://prove2.me/theorems/c15d4abd-b508-5651-8120-fce92531289f
-- title:
--   Rec One: mem cyc Alg iff
-- statement:
--   The Rec One construction uses the mem cyc Alg iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemInertiaInvariantsCyclotomicAlgebraIff.lean#L11-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemInertiaInvariantsCyclotomicAlgebraIff.lean#L11-L72

import Mathlib
import Definitions.hex_80.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemCycAlgOfPow
import Definitions.hex_b2.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPolynomialInPrimitiveRootOfInertiaFixedStatement
import Definitions.hex_81.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedCycModOfFixedCycZ
import Definitions.hex_3b.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_KumValUnique
import Definitions.hex_71.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemInertiaInvariantsCyclotomicAlgebraIff
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.RecOne GlobalTheory.AlmostEt
open scoped Matrix NNReal
open GlobalTheory GlobalTheory.RecOne

theorem GlobalTheory.RecOne.mem_cycAlg_iff : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ x : A, x ∈ cycAlg l A ↔ ∀ s ∈ ineCyc l A, s (x : Ω) = x := by sorry
