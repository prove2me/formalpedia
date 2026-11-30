-- Prove2me | Theorems.hex_6c.hex_a5.Thm_GlobalTheory_GLm_HcAssoc_inPar_iff
-- name    : GlobalTheory.GLm.HcAssoc.inPar_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:09:58.429806+00:00
-- url     : https://prove2.me/theorems/6ca5b01f-09d1-5e02-8cff-87bea9055aa9
-- title:
--   Hc Assoc: in Par iff
-- statement:
--   The Hc Assoc construction uses the in Par iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BlockParabolicProductExtendedByZeroAssoc.lean#L189-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BlockParabolicProductExtendedByZeroAssoc.lean#L189-L203

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFielStatement
import Definitions.hex_7f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicProductExtendedByZeroAssoc
import Theorems.hex_87.hex_29.Thm_GlobalTheory_GLm_ParBasic_inPar_iff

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

theorem GlobalTheory.GLm.HcAssoc.inPar_iff {a n : ℕ} (M : Mt g n) :
    InPar a M ↔ ∀ i j : ℕ, i < n → j < a → a ≤ i → entN M i j = 0 := by sorry
