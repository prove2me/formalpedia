-- Prove2me | Theorems.hex_9f.hex_9a.Thm_LateralTheory_CohomologicalPurity_MatPf_red
-- name    : LateralTheory.CohomologicalPurity.MatPf.red
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:35:44.577583+00:00
-- url     : https://prove2.me/theorems/9f9a8221-3b8b-5459-b113-288371ee6fc0
-- title:
--   Mat Pf: red
-- statement:
--   The Mat Pf construction uses the red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafMatPf.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafMatPf.lean#L16-L20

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

theorem LateralTheory.CohomologicalPurity.MatPf.red {d : ℕ} {A : Type} [CommRing A] (x y : Fin d → A) (N N' T : Matrix (Fin d) (Fin d) A)
    (hy : y = N *ᵥ x) (hx : x = N' *ᵥ y) : y = (N + T * (1 - N' * N)) *ᵥ x := by sorry
