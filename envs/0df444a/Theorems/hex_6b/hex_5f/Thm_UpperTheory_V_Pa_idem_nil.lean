-- Prove2me | Theorems.hex_6b.hex_5f.Thm_UpperTheory_V_Pa_idem_nil
-- name    : UpperTheory.V.Pa.idem_nil
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:01:46.947358+00:00
-- url     : https://prove2.me/theorems/6b5f0f03-28a5-5069-b94c-3191f7a49209
-- title:
--   Pa: idem nil
-- statement:
--   The Pa construction uses the idem nil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ClosureConjugation/IdemNil.lean#L14-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ClosureConjugation/IdemNil.lean#L14-L46

import Definitions.hex_d3.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ClosureConjugation_GrAlg
import Definitions.hex_2f.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_ChEltOne
import Definitions.hex_74.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_HomTwo
import Definitions.hex_cb.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DIdemRank
import Definitions.hex_c6.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ClosureConjugation_IdemNil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.CA UpperTheory.V.Pa Polynomial
open scoped TensorProduct

theorem UpperTheory.V.Pa.idem_nil :
    ∀ {B E F : Type} [CommRing B] [IsLocalRing B] [Ring E] [Algebra B E] [Field F] [Algebra B F] {n : ℕ} (D : Det n B E) (r : E →ₐ[B] Matrix (Fin n) (Fin n) F), D.IsCH → RingHom.ker (algebraMap B F) = maximalIdeal B → (∀ y, (D.chi y).map (algebraMap B F) = (r y).charpoly) → (∀ y, r y = 0 → ∃ M : ℕ, y ^ M ∈ maximalIdeal B • (⊤ : Submodule B E)) ∧ ∀ (e : E) (i : Fin n), IsIdempotentElem e → r e = single i i 1 → D.D B[X] (1 + X ⊗ₜ e) = 1 + X := by sorry
