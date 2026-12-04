-- Prove2me | Theorems.hex_d0.hex_2a.Thm_GlobalTheory_PMon_BdRTied_fil_anti_le
-- name    : GlobalTheory.PMon.BdRTied.fil_anti_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:36:24.26957+00:00
-- url     : https://prove2.me/theorems/d02a97a8-f7ba-5e00-aa08-070b61b24eec
-- title:
--   Bd RTied: fil anti le
-- statement:
--   The Bd RTied construction uses the fil anti le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeRhamPeriodRingFieldTPowFiltrationUnits.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeRhamPeriodRingFieldTPowFiltrationUnits.lean#L23-L26

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_2a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamPeriodRingFieldTPowFiltrationUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.BdRTied
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)

theorem GlobalTheory.PMon.BdRTied.fil_anti_le {a b : ℤ} (h : a ≤ b) (x : P.R.BdR) (hx : x ∈ Fil P b) : x ∈ Fil P a := by sorry
