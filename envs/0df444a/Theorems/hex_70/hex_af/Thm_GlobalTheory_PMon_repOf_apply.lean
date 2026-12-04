-- Prove2me | Theorems.hex_70.hex_af.Thm_GlobalTheory_PMon_repOf_apply
-- name    : GlobalTheory.PMon.repOf_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:01:34.980682+00:00
-- url     : https://prove2.me/theorems/70af4558-00e3-5d25-87e2-8766c9f562d1
-- title:
--   PMon: rep Of apply
-- statement:
--   The PMon construction uses the rep Of apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ToMatrixRepOf.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ToMatrixRepOf.lean#L16-L17

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_05.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToMatrixRepOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PMon
variable {F G ι : Type} [Field F] [Group G] [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.PMon.repOf_apply (ρ₀ : G →* GL ι F) (g : G) (v : ι → F) :
    repOf ρ₀ g v = (ρ₀ g : Matrix ι ι F).mulVec v := by sorry

attribute [defeq] GlobalTheory.PMon.repOf_apply
