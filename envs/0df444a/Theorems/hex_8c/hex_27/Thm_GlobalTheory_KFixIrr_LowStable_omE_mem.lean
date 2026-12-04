-- Prove2me | Theorems.hex_8c.hex_27.Thm_GlobalTheory_KFixIrr_LowStable_omE_mem
-- name    : GlobalTheory.KFixIrr.LowStable.omE_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:10:46.91999+00:00
-- url     : https://prove2.me/theorems/8c271ba4-7dba-55dd-83db-b7e1c61eace4
-- title:
--   Low Stable: om E mem
-- statement:
--   The Low Stable construction uses the om E mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestDegreeComponentInvariant.lean#L60-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestDegreeComponentInvariant.lean#L60-L69

import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActDualPairCommutingLieActions
import Definitions.hex_be.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Kronecker
noncomputable section
open Formalism.BasicNotions.TH MvPolynomial
open GlobalTheory GlobalTheory.KFixIrr GlobalTheory.KFixIrr.LowStable

theorem GlobalTheory.KFixIrr.LowStable.omE_mem {P Q R S : ℕ} (l l' : Ln P Q R S) (h : linePos l = linePos l') :
    omE l l' ∈ nonRaising (Ln P Q R S) := by sorry
