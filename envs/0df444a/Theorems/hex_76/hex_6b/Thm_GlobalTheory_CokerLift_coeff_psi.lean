-- Prove2me | Theorems.hex_76.hex_6b.Thm_GlobalTheory_CokerLift_coeff_psi
-- name    : GlobalTheory.CokerLift.coeff_psi
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:04:14.504466+00:00
-- url     : https://prove2.me/theorems/766b2978-8c65-5f73-8478-40b5bb8520c3
-- title:
--   Coker Lift: coeff psi
-- statement:
--   The Coker Lift construction uses the coeff psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/KillsCokerAllOfKillsCokerPhiModuleLattice.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/KillsCokerAllOfKillsCokerPhiModuleLattice.lean#L19-L20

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

theorem GlobalTheory.CokerLift.coeff_psi (l : ℕ) (f : K⟦X⟧) (n : ℕ) : coeff n (psi l f) = coeff (l * n) f := by sorry
