-- Prove2me | Theorems.hex_6f.hex_f9.Thm_PositivityTheory_RgUd_Form_U_Shell_avgL_smul
-- name    : PositivityTheory.RgUd.Form.U.Shell.avgL_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:21:42.428206+00:00
-- url     : https://prove2.me/theorems/6ff99aeb-ef8a-5b9f-bacd-577ae3924655
-- title:
--   Shell: avg L smul
-- statement:
--   The Shell construction uses the avg L smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/PositiveShells/ExistsMemBall.lean#L382-L394
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/PositiveShells/ExistsMemBall.lean#L382-L394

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
variable {m N : ℕ} {h : m + 2 ≤ N} {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin N) k) V}

theorem PositivityTheory.RgUd.Form.U.Shell.avgL_smul [DecidableEq (Fin (m + 1) → k)] (T : Finset (Fin (m + 1) → k)) (z : kˣ) (v : V) :
    avgL h π (T.image fun t => z • t) (π (scalAt k (m + 1) N (by omega) z) v) =
      π (scalAt k (m + 1) N (by omega) z) (avgL h π T v) := by sorry
