-- Prove2me | Theorems.hex_5b.hex_79.Thm_PositivityTheory_RgUd_Form_U_Shell_colEl_twKer
-- name    : PositivityTheory.RgUd.Form.U.Shell.colEl_twKer
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:52:23.029641+00:00
-- url     : https://prove2.me/theorems/5b79c672-4284-59d8-8aba-bb90a9c90caa
-- title:
--   Shell: col El tw Ker
-- statement:
--   The Shell construction uses the col El tw Ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/PositiveShells/ContinuousColElVal.lean#L335-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/PositiveShells/ContinuousColElVal.lean#L335-L350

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

theorem PositivityTheory.RgUd.Form.U.Shell.colEl_twKer (ψ : AddChar k Circle) {m N : ℕ} (h : m + 2 ≤ N) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V) (x : Fin (m + 1) → k) {v : V}
    (hv : v ∈ twKer π (derUnip k N (m + 2)) (lvlChar k ψ N (m + 2))) :
    π (colEl k m N h x) v ∈ twKer π (derUnip k N (m + 2)) (lvlChar k ψ N (m + 2)) := by sorry
