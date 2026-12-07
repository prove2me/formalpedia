-- Prove2me | Theorems.hex_b5.hex_92.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__SdExistN_exists_sdW_tuples_ec8349253d01
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__SdExistN_exists_sdW_tuples_ec8349253d01
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:18:34.696481+00:00
-- url     : https://prove2.me/theorems/b592883e-c250-5204-8d4f-a7864084495e
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Sd Exist N exists sd W tuples ec8349253d01: P2 M Global Theory Companion Theory Hypotheses  Sd Exist N exists sd W tuples ec8349253d01
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Sd Exist N exists sd W tuples ec8349253d01 construction uses the P2 M Global Theory Companion Theory Hypotheses  Sd Exist N exists sd W tuples ec8349253d01 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsSelfdualMeasureHermitianTuples.lean#L10-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsSelfdualMeasureHermitianTuples.lean#L10-L39

import Mathlib
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_ec.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsSelfDualForm
import Definitions.hex_1e.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSelfdualMeasureHermitianTuples
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU NumberField MeasureTheory
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.SdExistN

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__SdExistN_exists_sdW_tuples_ec8349253d01 : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ ψ : AddChar (AF F) ℂ, IsCharAF F ψ → ∀ n : ℕ, ∃ μ : Measure (Fin n → Fin M → AF F ⊗[F] E), SdW F E σ M J (AF F) ψ n μ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«SdExistN».«exists_sdW_tuples» := P2M_GlobalTheory_CompanionTheory_Hypotheses__SdExistN_exists_sdW_tuples_ec8349253d01
