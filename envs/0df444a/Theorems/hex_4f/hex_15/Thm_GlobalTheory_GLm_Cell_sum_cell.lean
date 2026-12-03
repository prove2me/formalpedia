-- Prove2me | Theorems.hex_4f.hex_15.Thm_GlobalTheory_GLm_Cell_sum_cell
-- name    : GlobalTheory.GLm.Cell.sum_cell
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:27:14.561669+00:00
-- url     : https://prove2.me/theorems/4f157858-c39b-4568-a90b-a9c6ed8bd36f
-- title:
--   Cell: sum cell
-- statement:
--   The Cell construction uses the sum cell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MackeyCellTermOfBlockSizes.lean#L276-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MackeyCellTermOfBlockSizes.lean#L276-L344

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_2f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MackeyCellTermOfBlockSizes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.Cell
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
set_option synthInstance.maxSize 2000

theorem GlobalTheory.GLm.Cell.sum_cell (p q r s : ℕ) (Λ : Gn g (p + q) → Gn g (r + s) → ℂ) (Φ : Gn g (p + r) → Gn g (q + s) → ℂ) :
    (∑ τ : Tup g p q r s, if Good τ then Λ τ.2.2.1 τ.2.2.2.1 * Φ τ.2.2.2.2.1 τ.2.2.2.2.2 else 0) =
    ∑ x : Gn g (p + q + (r + s)), if InPar (p + q) (x : Mt g (p + q + (r + s))) ∧
        InPar (p + r) (cj (p + r) (p + q) p (x : Mt g (p + q + (r + s)))) then
      Λ (toG (tl (p + q) (x : Mt g (p + q + (r + s))))) (toG (br (p + q) (r + s) (x : Mt g (p + q + (r + s))))) *
      Φ (toG (tl (p + r) (cj (p + r) (p + q) p (x : Mt g (p + q + (r + s))))))
        (toG (br (p + r) (q + s) (cj (p + r) (p + q) p (x : Mt g (p + q + (r + s)))))) else 0 := by sorry
