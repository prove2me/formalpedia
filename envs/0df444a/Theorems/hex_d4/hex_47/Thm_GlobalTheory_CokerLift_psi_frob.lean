-- Prove2me | Theorems.hex_d4.hex_47.Thm_GlobalTheory_CokerLift_psi_frob
-- name    : GlobalTheory.CokerLift.psi_frob
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:07:07.051936+00:00
-- url     : https://prove2.me/theorems/d4476b9a-697d-4518-b577-fa30816d684d
-- title:
--   Coker Lift: psi frob
-- statement:
--   The Coker Lift construction uses the psi frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/KillsCokerAllOfKillsCokerPhiModuleLattice.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/KillsCokerAllOfKillsCokerPhiModuleLattice.lean#L60-L63

import Mathlib
import Definitions.hex_8c.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RepresentationBounds
import Definitions.hex_f3.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KillsCokerAllOfKillsCokerPhiModuleLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CokerLift
open PowerSeries GlobalTheory.BK Matrix
variable {K : Type} [NormedField K]

theorem GlobalTheory.CokerLift.psi_frob (l : ℕ) [Fact l.Prime] (g : K⟦X⟧) : psi l (frob K l g) = g := by sorry
