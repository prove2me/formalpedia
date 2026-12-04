-- Prove2me | Theorems.hex_9b.hex_35.Thm_GlobalTheory_UAut_lower_iff
-- name    : GlobalTheory.UAut.lower_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:20:16.424598+00:00
-- url     : https://prove2.me/theorems/9b352f78-3d3a-512f-a280-5a4226f30ace
-- title:
--   UAut: lower iff
-- statement:
--   The UAut construction uses the lower iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/LocallyCompactUnipFlag.lean#L74-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/LocallyCompactUnipFlag.lean#L74-L83

import Mathlib
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
import Definitions.hex_0f.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactUnipFlag
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.Mem.UnipCocompact
open Formalism.UG (cT cT_mul cT_one)
open scoped TensorProduct
open GlobalTheory GlobalTheory.UAut
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ}
variable {σ J}

theorem GlobalTheory.UAut.lower_iff {C : Matrix (Fin n) (Fin r) E} {d : Fin r → ℕ} {m : Matrix (Fin n) (Fin n) (AF F ⊗[F] E)} :
    (∀ i, ∃ a : Fin r → AF F ⊗[F] E, (∀ j, d i ≤ d j → a j = 0) ∧
      m *ᵥ (fun k => inclR (F := F) (AF F) (C k i)) = adMat F C *ᵥ a) ↔
    ∃ A : Matrix (Fin r) (Fin r) (AF F ⊗[F] E), (∀ j i, d i ≤ d j → A j i = 0) ∧ m * adMat F C = adMat F C * A := by sorry
