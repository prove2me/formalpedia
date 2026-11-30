-- Prove2me | Theorems.hex_72.hex_b9.Thm_LateralTheory_CohomologicalPurity_Hz_LeafRootStd_of
-- name    : LateralTheory.CohomologicalPurity.Hz.LeafRootStd_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:45:39.333384+00:00
-- url     : https://prove2.me/theorems/72b93d6f-14f7-5786-bc5e-ca4f4126ab78
-- title:
--   Hz: Leaf Root Std of
-- statement:
--   The Hz construction uses the Leaf Root Std of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRootStdPf.lean#L31-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRootStdPf.lean#L31-L130

import Definitions.hex_34.hex_6e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRootPf
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.RingHom.Etale
import Definitions.hex_60.hex_e9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRootStdPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz

theorem LateralTheory.CohomologicalPurity.Hz.LeafRootStd_of : LeafRootStd := by sorry
