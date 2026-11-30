-- Prove2me | Theorems.hex_d8.hex_e3.Thm_GlobalTheory_TorsionForm_FlatAcyc_Cross_anticomm
-- name    : GlobalTheory.TorsionForm.FlatAcyc.Cross.anticomm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:33:42.215859+00:00
-- url     : https://prove2.me/theorems/d8e31bd4-a0b7-4f6a-a741-75445b749a6d
-- title:
--   Cross: anticomm
-- statement:
--   The Cross construction uses the anticomm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedDbarPartialCommutation.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedDbarPartialCommutation.lean#L24-L29

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_30.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeContrSelfApply
import Definitions.hex_c6.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedDbarPartialCommutation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc GlobalTheory.TorsionForm.FlatAcyc.Cross

theorem GlobalTheory.TorsionForm.FlatAcyc.Cross.anticomm {g : ℕ} (c d : Fin g) (Y : Ext (0 + 0 + g)) :
    wedge (dzb 0 d) (contr (dzb 0 c) Y) + contr (dzb 0 c) (wedge (dzb 0 d) Y) =
      if c = d then Y else 0 := by sorry
