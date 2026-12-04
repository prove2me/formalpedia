-- Prove2me | Theorems.hex_4e.hex_4b.Thm_GlobalTheory_GLq_Mackey_right_term
-- name    : GlobalTheory.GLq.Mackey.right_term
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:17:40.932898+00:00
-- url     : https://prove2.me/theorems/4e4b266f-8ebc-50df-94fa-37ef47b67aee
-- title:
--   Mackey: right term
-- statement:
--   The Mackey construction uses the right term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MackeyFormulaHarishChandraRestrictionInduction.lean#L129-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MackeyFormulaHarishChandraRestrictionInduction.lean#L129-L169

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_21.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardDoubleCosetMulCardInter
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_bf.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsShuffle
import Definitions.hex_2f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MackeyCellTermOfBlockSizes
import Definitions.hex_8e.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Reciprocity
import Definitions.hex_75.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraInductionRestrictionIsClassFunctionStatement
import Definitions.hex_92.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MackeyFormulaHarishChandraRestrictionInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.Mackey
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLq.Mackey.right_term (a b c d n i : ℕ) (hn1 : n = a + b) (hn2 : n = c + d) (hia : i ≤ a) (hic : i ≤ c)
    (hcb : c - i ≤ b) (Φ : Gn g a → Gn g b → ℂ) (Λ : Gn g c → Gn g d → ℂ)
    (hΛ1 : ∀ y, IsClass fun x => Λ x y) (hΛ2 : ∀ x, IsClass (Λ x)) :
    mean (fun p : Gn g c × Gn g d => Λ p.1 p.2 * hcT i (c - i) (fun y₁ y₃ => hcT (a - i) (b - (c - i))
      (fun y₂ y₄ => res i (a - i) (fun x => res (c - i) (b - (c - i)) (Φ x) y₃ y₄) y₁ y₂) d p.2) c p.1) =
    mean (fun y : (Gn g i × Gn g (a - i)) × (Gn g (c - i) × Gn g (b - (c - i))) =>
      res i (c - i) (fun z => res (a - i) (b - (c - i)) (Λ z) y.1.2 y.2.2) y.1.1 y.2.1 *
        res i (a - i) (fun x => res (c - i) (b - (c - i)) (Φ x) y.2.1 y.2.2) y.1.1 y.1.2) := by sorry
