-- Prove2me | Theorems.hex_6e.hex_83.Thm_LateralTheory_CohomologicalPurity_MatPf_fld
-- name    : LateralTheory.CohomologicalPurity.MatPf.fld
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:35:52.060217+00:00
-- url     : https://prove2.me/theorems/6e83283f-b3cc-5666-9f24-2f3a202db055
-- title:
--   Mat Pf: fld
-- statement:
--   The Mat Pf construction uses the fld property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafMatPf.lean#L39-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafMatPf.lean#L39-L77

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_25.hex_9c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafMatPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.MatPf

theorem LateralTheory.CohomologicalPurity.MatPf.fld {d : ℕ} {k : Type} [Field k] (N E N' : Matrix (Fin d) (Fin d) k) (h : N' * N + E = 1) :
    ∃ T : Matrix (Fin d) (Fin d) k, ∀ s : k, s ≠ 0 → (N + (s • T) * E).det ≠ 0 := by sorry
