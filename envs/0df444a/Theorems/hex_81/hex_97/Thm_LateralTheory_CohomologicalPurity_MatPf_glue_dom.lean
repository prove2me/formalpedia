-- Prove2me | Theorems.hex_81.hex_97.Thm_LateralTheory_CohomologicalPurity_MatPf_glue_dom
-- name    : LateralTheory.CohomologicalPurity.MatPf.glue_dom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:35:38.541116+00:00
-- url     : https://prove2.me/theorems/81972681-1550-5312-833b-243db12fe726
-- title:
--   Mat Pf: glue dom
-- statement:
--   The Mat Pf construction uses the glue dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafMatPf.lean#L22-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafMatPf.lean#L22-L37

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

theorem LateralTheory.CohomologicalPurity.MatPf.glue_dom (hD : ∀ (d : ℕ) (D : Type) [CommRing D] [IsDomain D] (N E N' : Matrix (Fin d) (Fin d) D),
    N' * N + E = 1 → ∃ T : Matrix (Fin d) (Fin d) D, (N + T * E).det ≠ 0) : LateralTheory.CohomologicalPurity.Cl.LeafMat := by sorry
