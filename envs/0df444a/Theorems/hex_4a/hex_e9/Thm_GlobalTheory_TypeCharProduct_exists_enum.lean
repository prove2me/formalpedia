-- Prove2me | Theorems.hex_4a.hex_e9.Thm_GlobalTheory_TypeCharProduct_exists_enum
-- name    : GlobalTheory.TypeCharProduct.exists_enum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:22:10.491145+00:00
-- url     : https://prove2.me/theorems/4ae992bd-312e-54f7-b02f-45cf292dc5b6
-- title:
--   Type Char Product: exists enum
-- statement:
--   The Type Char Product construction uses the exists enum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInducedTypeCharEqProductList.lean#L236-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInducedTypeCharEqProductList.lean#L236-L302

import Mathlib
import Definitions.hex_6a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelsCharOne
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_4b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypeCharacterConjugateInverse
import Definitions.hex_0e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInducedTypeCharEqProductList
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters GlobalTheory.ParamLabel GlobalTheory.GLq
open scoped Classical
open GlobalTheory GlobalTheory.TypeCharProduct
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.TypeCharProduct.exists_enum {ι κ : Type} [LinearOrder κ] (b : ι → κ) (d : κ → ℕ) (α : ∀ c, Gn p (d c) → ℂ)
    (j : ∀ c, Fin (d c) → ι) (hj : ∀ c, Function.Injective (j c)) (hb : ∀ c t, b (j c t) = c)
    (hs : ∀ i, ∃ t, j (b i) t = i) (l : List κ) (hl : l.Pairwise (· < ·)) :
    ∃ σ : Fin (degL (l.map fun c => (⟨d c, α c⟩ : Pc p))) → ι, Function.Injective σ ∧ (∀ t, b (σ t) ∈ l) ∧
      (∀ i, b i ∈ l → ∃ t, σ t = i) ∧ ∀ M : Matrix ι ι (ZMod p),
        (stdP (l.map fun c => (⟨d c, α c⟩ : Pc p)) _ (M.submatrix σ σ) ↔
          ∀ i k, b i ∈ l → b k ∈ l → b k < b i → M i k = 0) ∧
        stdF (l.map fun c => (⟨d c, α c⟩ : Pc p)) _ (M.submatrix σ σ) =
          (l.map fun c => α c (toG (M.submatrix (j c) (j c)))).prod := by sorry
