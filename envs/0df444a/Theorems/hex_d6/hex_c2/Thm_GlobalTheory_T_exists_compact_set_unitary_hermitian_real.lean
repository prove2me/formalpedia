-- Prove2me | Theorems.hex_d6.hex_c2.Thm_GlobalTheory_T_exists_compact_set_unitary_hermitian_real
-- name    : GlobalTheory.T.exists_compact_set_unitary_hermitian_real
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:23:16.516384+00:00
-- url     : https://prove2.me/theorems/d6c2a72c-9b86-5a1a-aebb-61ad4b253042
-- title:
--   T: exists compact set unitary hermitian real
-- statement:
--   The T construction uses the exists compact set unitary hermitian real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactSetUnitaryHermitianRealStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactSetUnitaryHermitianRealStatement.lean#L8-L9

import Mathlib
import Definitions.hex_1f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactSetUnitaryHermitianReal
import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_f3.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactSetUnitaryHermitianRealStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_compact_set_unitary_hermitian_real : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (K : Type) [NontriviallyNormedField K] [ProperSpace K] [Algebra F K] (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → (∀ u : Fin M → K ⊗[F] E, hR K σ J u u = 0 → u = 0) → ∃ C : Set (K ⊗[F] E), IsCompact C ∧ ∀ g : Matrix (Fin M) (Fin M) (K ⊗[F] E), Formalism.UG.cT (sigR K σ) g * JR K J * g = JR K J → ∀ i j, g i j ∈ C := by sorry
