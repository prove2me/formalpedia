-- Prove2me | Theorems.hex_bb.hex_4f.Thm_GlobalTheory_GLm_Cell_entN_fun
-- name    : GlobalTheory.GLm.Cell.entN_fun
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:17:54.897624+00:00
-- url     : https://prove2.me/theorems/bb4f402d-dcd5-4b92-91e3-6d2ee0500be9
-- title:
--   Cell: ent N fun
-- statement:
--   The Cell construction uses the ent N fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MackeyCellTermOfBlockSizes.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MackeyCellTermOfBlockSizes.lean#L14-L16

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

theorem GlobalTheory.GLm.Cell.entN_fun {n : ℕ} (f : ℕ → ℕ → ZMod g) {u v : ℕ} (hu : u < n) (hv : v < n) :
    entN (show Mt g n from fun i j : Fin n => f i j) u v = f u v := by sorry
