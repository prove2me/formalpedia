-- Prove2me | Theorems.hex_56.hex_1d.Thm_LateralTheory_E_StageBPf_StageB_of
-- name    : LateralTheory.E.StageBPf.StageB_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:03:05.931518+00:00
-- url     : https://prove2.me/theorems/561d29b7-e69e-4c06-b42b-eb7bea4dee59
-- title:
--   Stage BPf: Stage B of
-- statement:
--   The Stage BPf construction uses the Stage B of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StageBPf.lean#L72-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StageBPf.lean#L72-L115

import Definitions.hex_82.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_ProEqvPfA
import Definitions.hex_36.hex_86.Def_Development_EtaleCohomology_EtaleSheaves_StageBPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CoverCut LateralTheory.E.ProEqvPf
open LateralTheory LateralTheory.E LateralTheory.E.StageBPf

theorem LateralTheory.E.StageBPf.StageB_of : StageB := by sorry
