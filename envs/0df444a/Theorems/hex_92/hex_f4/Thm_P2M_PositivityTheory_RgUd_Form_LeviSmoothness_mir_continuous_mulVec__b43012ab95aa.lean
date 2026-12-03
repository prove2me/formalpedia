-- Prove2me | Theorems.hex_92.hex_f4.Thm_P2M_PositivityTheory_RgUd_Form_LeviSmoothness_mir_continuous_mulVec__b43012ab95aa
-- name    : P2M_PositivityTheory_RgUd_Form_LeviSmoothness_mir_continuous_mulVec__b43012ab95aa
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T02:33:47.105809+00:00
-- url     : https://prove2.me/theorems/92f4b30e-7b58-530f-b4ce-2c0eb50ea216
-- title:
--   P2 M Positivity Theory Rg Ud Form Levi Smoothness mir continuous mul Vec  b43012ab95aa: P2 M Positivity Theory Rg Ud Form Levi Smoothness mir continuous mul Vec  b43012ab95aa
-- statement:
--   The P2 M Positivity Theory Rg Ud Form Levi Smoothness mir continuous mul Vec  b43012ab95aa construction uses the P2 M Positivity Theory Rg Ud Form Levi Smoothness mir continuous mul Vec  b43012ab95aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/SelfAdjointForms/MirabolicVectors/ContinuousMulVec.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/SelfAdjointForms/MirabolicVectors/ContinuousMulVec.lean#L31-L32

import Definitions.hex_db.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_FixK
import Definitions.hex_ae.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelIndexLatticeEqHaarDetStatement
import Definitions.hex_d7.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_MirabolicVectors_ContinuousMulVec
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
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.LeviSmoothness PositivityTheory.RgUd.Form.LeviSmoothness.mir
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.ColumnElementGluing PositivityTheory.RgUd.Form.LeviSmoothness
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_PositivityTheory_RgUd_Form_LeviSmoothness_mir_continuous_mulVec__b43012ab95aa {n : ℕ} (M : Matrix (Fin n) (Fin n) k) : Continuous fun x : Fin n → k => M *ᵥ x := by sorry

alias «PositivityTheory».«RgUd».«Form».«LeviSmoothness».«mir».«continuous_mulVec'» := P2M_PositivityTheory_RgUd_Form_LeviSmoothness_mir_continuous_mulVec__b43012ab95aa
