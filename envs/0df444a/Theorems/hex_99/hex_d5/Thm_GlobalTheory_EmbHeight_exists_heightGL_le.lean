-- Prove2me | Theorems.hex_99.hex_d5.Thm_GlobalTheory_EmbHeight_exists_heightGL_le
-- name    : GlobalTheory.EmbHeight.exists_heightGL_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:19:18.944022+00:00
-- url     : https://prove2.me/theorems/99d50840-69a8-54cc-9ecf-c5a7b4499968
-- title:
--   Emb Height: exists height GL le
-- statement:
--   The Emb Height construction uses the exists height GL le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryAdelicHeightOrthogonalEmbeddingLePow.lean#L108-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryAdelicHeightOrthogonalEmbeddingLePow.lean#L108-L150

import Mathlib
import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
import Definitions.hex_02.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAdelicHeightOrthogonalEmbeddingLePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.EmbHeight
open scoped NNReal TensorProduct
open NumberField IsDedekindDomain GlobalTheory.AdelicU Formalism.UG
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.EmbHeight.exists_heightGL_le (J : Matrix n m (AF F ⊗[F] E)) (P : Matrix m n (AF F ⊗[F] E))
    (K : Matrix n n (AF F ⊗[F] E)) :
    ∃ C : ℝ≥0, ∀ (X : GL n (AF F ⊗[F] E)) (x : GL m (AF F ⊗[F] E)),
      (X : Matrix n n (AF F ⊗[F] E)) = J * (x : Matrix m m (AF F ⊗[F] E)) * P + K →
      ((X⁻¹ : GL n (AF F ⊗[F] E)) : Matrix n n (AF F ⊗[F] E)) =
        J * ((x⁻¹ : GL m (AF F ⊗[F] E)) : Matrix m m (AF F ⊗[F] E)) * P + K →
      heightGL F X ≤ C * heightGL F x := by sorry
