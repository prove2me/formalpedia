-- Prove2me | Theorems.hex_7b.hex_d8.Thm_PositivityTheory_RgUd_Form_U_Shell_avgL_sub_mem
-- name    : PositivityTheory.RgUd.Form.U.Shell.avgL_sub_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:21:42.845671+00:00
-- url     : https://prove2.me/theorems/7bd82d90-ef58-5d95-bf59-abdaeb08c540
-- title:
--   Shell: avg L sub mem
-- statement:
--   The Shell construction uses the avg L sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/PositiveShells/ExistsMemBall.lean#L143-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/PositiveShells/ExistsMemBall.lean#L143-L150

import Definitions.hex_c6.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_PositiveShells_ContinuousColElVal
import Definitions.hex_d0.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_PositiveShells_ExistsMemBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir ValuativeRel
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Shell
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {m N : ℕ} (h : m + 2 ≤ N) {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V)
variable {h π}

theorem PositivityTheory.RgUd.Form.U.Shell.avgL_sub_mem (ψ : AddChar k Circle) {A H : AddSubgroup (Fin (m + 1) → k)} {T : Finset (Fin (m + 1) → k)}
    (hT : IsTr A H T) (v : V) : v - avgL h π T v ∈ DerKer k ψ π m := by sorry
