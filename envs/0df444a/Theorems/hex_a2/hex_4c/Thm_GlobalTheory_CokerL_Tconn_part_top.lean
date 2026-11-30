-- Prove2me | Theorems.hex_a2.hex_4c.Thm_GlobalTheory_CokerL_Tconn_part_top
-- name    : GlobalTheory.CokerL.Tconn.part_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:17:22.918384+00:00
-- url     : https://prove2.me/theorems/a24c5a81-a8ab-5894-82a8-840d2fed8ee2
-- title:
--   Tconn: part top
-- statement:
--   The Tconn construction uses the part top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EulerDerivationPreservesBreuilKisinSumSubmodule.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EulerDerivationPreservesBreuilKisinSumSubmodule.lean#L18-L20

import Mathlib
import Definitions.hex_f2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiagScaleApply
import Definitions.hex_eb.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerDerivationPreservesBreuilKisinSumSubmodule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.CokerL GlobalTheory.CokerL.Tconn

theorem GlobalTheory.CokerL.Tconn.part_top {K O κ : Type} {a : ℕ} [NormedField K] [CommRing O] [Algebra O K]
    (V : Submodule O (Vec K a κ)) : GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds.part ⊤ V = V := by sorry
