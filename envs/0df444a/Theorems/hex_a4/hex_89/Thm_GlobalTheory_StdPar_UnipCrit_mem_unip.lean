-- Prove2me | Theorems.hex_a4.hex_89.Thm_GlobalTheory_StdPar_UnipCrit_mem_unip
-- name    : GlobalTheory.StdPar.UnipCrit.mem_unip
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:46:50.24009+00:00
-- url     : https://prove2.me/theorems/a489d199-acaf-5c18-b7ab-da197781f309
-- title:
--   Unip Crit: mem unip
-- statement:
--   The Unip Crit construction uses the mem unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardParabolicColumnStable.lean#L44-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardParabolicColumnStable.lean#L44-L74

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_55.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalFieldNormValuation
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardParabolicColumnStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
open Matrix
open GlobalTheory GlobalTheory.StdPar GlobalTheory.StdPar.UnipCrit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : ℕ} {r : ℕ}

theorem GlobalTheory.StdPar.UnipCrit.mem_unip :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X : Matrix (Fin n) (Fin r) E)
    (S : Finset (Fin r)), (∀ k ∈ S, ∀ i ≤ k, i ∈ S) → ∀ i ∈ S, ∀ h : GAd σ J,
    (∀ h' ∈ ({h, h⁻¹} : Set (GAd σ J)),
      (∀ j : Fin r, (matHom _ σ J h').1 *ᵥ (adMat F X)ᵀ j - (adMat F X)ᵀ j ∈ GlobalTheory.StdPar.colSpan F X {l | l < j ∧ l ≤ i}) ∧
      ∀ y ∈ GlobalTheory.StdPar.colPerp σ J X {l | l ≤ i}, (matHom _ σ J h').1 *ᵥ y - y ∈ GlobalTheory.StdPar.colSpan F X {l | l ≤ i}) →
    h ∈ GlobalTheory.StdPar.unip σ J X S := by sorry
