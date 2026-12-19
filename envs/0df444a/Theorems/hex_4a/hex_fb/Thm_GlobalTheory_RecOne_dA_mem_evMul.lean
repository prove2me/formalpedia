-- Prove2me | Theorems.hex_4a.hex_fb.Thm_GlobalTheory_RecOne_dA_mem_evMul
-- name    : GlobalTheory.RecOne.dA_mem_evMul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T18:20:55.715021+00:00
-- url     : https://prove2.me/theorems/4afbf3fc-6a50-510b-82c9-25f0cf7686a7
-- title:
--   Rec One: d A mem ev Mul
-- statement:
--   The Rec One construction uses the d A mem ev Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SqPrimeSmulKaehlerDerivationEqSmulRootOfUnity.lean#L27-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SqPrimeSmulKaehlerDerivationEqSmulRootOfUnity.lean#L27-L43

import Mathlib
import Definitions.hex_80.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemCycAlgOfPow
import Definitions.hex_20.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlmostDualTraceDerivationMemSpanValues
import Definitions.hex_0d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationOnAdjoinMemSpanImage
import Definitions.hex_4c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlmostDualTraceDataCyclotomicAlgebraStatement
import Definitions.hex_74.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SqPrimeSmulKaehlerDerivationEqSmulRootOfUnity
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
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]

theorem GlobalTheory.RecOne.dA_mem_evMul (l : ℕ) [Fact l.Prime] (A : ValuationSubring Ω) {x : A} {n : ℕ}
    (hx : x ^ (l ^ n) = 1) : dA A x ∈ evMul l A := by sorry
