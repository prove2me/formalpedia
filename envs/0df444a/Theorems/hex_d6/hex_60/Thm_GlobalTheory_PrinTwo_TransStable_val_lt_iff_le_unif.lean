-- Prove2me | Theorems.hex_d6.hex_60.Thm_GlobalTheory_PrinTwo_TransStable_val_lt_iff_le_unif
-- name    : GlobalTheory.PrinTwo.TransStable.val_lt_iff_le_unif
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:57:59.291033+00:00
-- url     : https://prove2.me/theorems/d660bdf3-daa0-4be2-a43e-16400dbe8ae1
-- title:
--   Trans Stable: val lt iff le unif
-- statement:
--   The Trans Stable construction uses the val lt iff le unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RadialElementDifferenceExists.lean#L47-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RadialElementDifferenceExists.lean#L47-L54

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_36.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RadialElementDifferenceExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.TransStable
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.PrinTwo.TransStable.val_lt_iff_le_unif {ϖ : kˣ} (hϖ : ex (ϖ : k) = -1) (x : k) {y : k} (hy : y ≠ 0) :
    valuation k x < valuation k y ↔ valuation k x ≤ valuation k ((ϖ : k) * y) := by sorry
