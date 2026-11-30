-- Prove2me | Theorems.hex_c5.hex_29.Thm_GlobalTheory_SepReal_hsn_sq
-- name    : GlobalTheory.SepReal.hsn_sq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:02:01.564796+00:00
-- url     : https://prove2.me/theorems/c52910a3-110b-59dd-ac3a-b38f7ba2c77e
-- title:
--   Sep Real: hsn sq
-- statement:
--   The Sep Real construction uses the hsn sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryStabiliserEmbeddingNormLaws.lean#L168-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryStabiliserEmbeddingNormLaws.lean#L168-L169

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_99.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryStabiliserEmbeddingNormLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SepReal
variable {n : ℕ}

theorem GlobalTheory.SepReal.hsn_sq {m : ℕ} (g : Mat m) : hsn g ^ 2 = ∑ a, ∑ b, ‖g a b‖ ^ 2 := by sorry
