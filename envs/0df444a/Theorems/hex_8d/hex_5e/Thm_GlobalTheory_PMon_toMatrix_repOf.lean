-- Prove2me | Theorems.hex_8d.hex_5e.Thm_GlobalTheory_PMon_toMatrix_repOf
-- name    : GlobalTheory.PMon.toMatrix_repOf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:43:30.212905+00:00
-- url     : https://prove2.me/theorems/8d5ebaa8-9d9b-5aaa-b5d2-03d21e974bfc
-- title:
--   PMon: to Matrix rep Of
-- statement:
--   The PMon construction uses the to Matrix rep Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ToMatrixRepOf.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ToMatrixRepOf.lean#L19-L22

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

theorem GlobalTheory.PMon.toMatrix_repOf (ρ₀ : G →* GL ι F) (g : G) :
    LinearMap.toMatrix (Pi.basisFun F ι) (Pi.basisFun F ι) (repOf ρ₀ g) = (ρ₀ g : Matrix ι ι F) := by sorry
