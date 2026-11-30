-- Prove2me | Theorems.hex_6b.hex_c3.Thm_GlobalTheory_GLm_Cell_sum_tup
-- name    : GlobalTheory.GLm.Cell.sum_tup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:20:55.719498+00:00
-- url     : https://prove2.me/theorems/6bc3c5b0-02da-4a5e-acfb-473a34f66230
-- title:
--   Cell: sum tup
-- statement:
--   The Cell construction uses the sum tup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MackeyCellTermOfBlockSizes.lean#L347-L383
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MackeyCellTermOfBlockSizes.lean#L347-L383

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

theorem GlobalTheory.GLm.Cell.sum_tup (p q r s : ℕ) (Λ : Gn g (p + q) → Gn g (r + s) → ℂ) (Φ : Gn g (p + r) → Gn g (q + s) → ℂ) :
    (∑ τ : Tup g p q r s, if Good τ then Λ τ.2.2.1 τ.2.2.2.1 * Φ τ.2.2.2.2.1 τ.2.2.2.2.2 else 0) =
    (Fintype.card (Fin p → Fin s → ZMod g) * ((g : ℂ) ^ (p * q) * g ^ (r * s) * g ^ (p * r) * g ^ (q * s))) *
      ∑ y : (Gn g p × Gn g r) × (Gn g q × Gn g s),
        res p q (fun z => res r s (Λ z) y.1.2 y.2.2) y.1.1 y.2.1 *
          res p r (fun x => res q s (Φ x) y.2.1 y.2.2) y.1.1 y.1.2 := by sorry
