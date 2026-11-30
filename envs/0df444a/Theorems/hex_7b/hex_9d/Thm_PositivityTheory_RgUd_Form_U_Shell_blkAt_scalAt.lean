-- Prove2me | Theorems.hex_7b.hex_9d.Thm_PositivityTheory_RgUd_Form_U_Shell_blkAt_scalAt
-- name    : PositivityTheory.RgUd.Form.U.Shell.blkAt_scalAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:52:46.751935+00:00
-- url     : https://prove2.me/theorems/7b9dba17-fc57-5a43-94a2-03390ed05592
-- title:
--   Shell: blk At scal At
-- statement:
--   The Shell construction uses the blk At scal At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/PositiveShells/ContinuousColElVal.lean#L213-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/PositiveShells/ContinuousColElVal.lean#L213-L231

import Definitions.hex_e3.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_DerKer
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedAbsCharacterization
import Definitions.hex_c6.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_PositiveShells_ContinuousColElVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Shell
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.RgUd.Form.U.Shell.blkAt_scalAt {m N : ℕ} (h : m + 2 ≤ N) (z : kˣ) :
    blkAt k (m + 1 + 1) N h (scalAt k (m + 1) (m + 1 + 1) (by omega) z) = scalAt k (m + 1) N (by omega) z := by sorry
