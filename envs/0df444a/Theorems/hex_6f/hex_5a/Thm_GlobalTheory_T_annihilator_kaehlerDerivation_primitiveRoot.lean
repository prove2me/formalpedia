-- Prove2me | Theorems.hex_6f.hex_5a.Thm_GlobalTheory_T_annihilator_kaehlerDerivation_primitiveRoot
-- name    : GlobalTheory.T.annihilator_kaehlerDerivation_primitiveRoot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T18:43:46.531837+00:00
-- url     : https://prove2.me/theorems/6f5a21b2-48f9-5118-9d4a-8114ae54174e
-- title:
--   T: annihilator kaehler Derivation primitive Root
-- statement:
--   The T construction uses the annihilator kaehler Derivation primitive Root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AnnihilatorKaehlerDerivationPrimitiveRootStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AnnihilatorKaehlerDerivationPrimitiveRootStatement.lean#L8-L9

import Mathlib
import Definitions.hex_cb.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AnnihilatorKaehlerDerivationPrimitiveRoot
import Mathlib
import Definitions.hex_80.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemCycAlgOfPow
import Definitions.hex_0f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AnnihilatorKaehlerDerivationPrimitiveRootStatement
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.annihilator_kaehlerDerivation_primitiveRoot : ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ (N : ℕ) (z : A), IsPrimitiveRoot (z : Ω) (l ^ N) → ∀ a : A, a • dA A z = 0 → ∃ w ∈ A, (l : Ω) ^ 4 * (a : Ω) = (l : Ω) ^ N * w := by sorry
