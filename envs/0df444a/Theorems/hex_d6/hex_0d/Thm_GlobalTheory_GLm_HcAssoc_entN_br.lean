-- Prove2me | Theorems.hex_d6.hex_0d.Thm_GlobalTheory_GLm_HcAssoc_entN_br
-- name    : GlobalTheory.GLm.HcAssoc.entN_br
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T21:10:43.838957+00:00
-- url     : https://prove2.me/theorems/d60d3d9a-962d-5201-b622-913f44c54137
-- title:
--   Hc Assoc: ent N br
-- statement:
--   The Hc Assoc construction uses the ent N br property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BlockParabolicProductExtendedByZeroAssoc.lean#L184-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BlockParabolicProductExtendedByZeroAssoc.lean#L184-L187

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFielStatement
import Definitions.hex_7f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicProductExtendedByZeroAssoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.HcAssoc
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLm.HcAssoc.entN_br {a m n : ℕ} (M : Mt g n) {i j : ℕ} (hi : i < m) (hj : j < m) :
    entN (br a m M) i j = entN M (a + i) (a + j) := by sorry
