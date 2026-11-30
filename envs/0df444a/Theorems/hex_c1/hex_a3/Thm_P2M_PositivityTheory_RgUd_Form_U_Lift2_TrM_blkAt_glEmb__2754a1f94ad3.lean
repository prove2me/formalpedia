-- Prove2me | Theorems.hex_c1.hex_a3.Thm_P2M_PositivityTheory_RgUd_Form_U_Lift2_TrM_blkAt_glEmb__2754a1f94ad3
-- name    : P2M_PositivityTheory_RgUd_Form_U_Lift2_TrM_blkAt_glEmb__2754a1f94ad3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:47:02.142807+00:00
-- url     : https://prove2.me/theorems/c1a3022b-01cf-5fd0-a258-3d46fc34ee32
-- title:
--   P2 M Positivity Theory Rg Ud Form U Lift2 Tr M blk At gl Emb  2754a1f94ad3: P2 M Positivity Theory Rg Ud Form U Lift2 Tr M blk At gl Emb  2754a1f94ad3
-- statement:
--   The P2 M Positivity Theory Rg Ud Form U Lift2 Tr M blk At gl Emb  2754a1f94ad3 construction uses the P2 M Positivity Theory Rg Ud Form U Lift2 Tr M blk At gl Emb  2754a1f94ad3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/SmoothColumnLifts/FinSumFinEquivSymmEq.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/SmoothColumnLifts/FinSumFinEquivSymmEq.lean#L60-L62

import Definitions.hex_40.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_AvgData
import Definitions.hex_6a.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_SmoothColumnLifts_FinSumFinEquivSymmEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir PositivityTheory.RgUd.Form
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Lift2 PositivityTheory.RgUd.Form.U.Lift2.TrM
variable {k : Type} [Field k]

theorem P2M_PositivityTheory_RgUd_Form_U_Lift2_TrM_blkAt_glEmb__2754a1f94ad3 (m N : ℕ) (h : m + 2 ≤ N) (h' : m + 1 ≤ N) (g : GL (Fin (m + 1)) k) :
    blkAt k (m + 1) N h' g = blkAt k (m + 2) N h (glEmb k (m + 1) g) := by sorry

alias «PositivityTheory».«RgUd».«Form».«U».«Lift2».«TrM».«blkAt_glEmb'» := P2M_PositivityTheory_RgUd_Form_U_Lift2_TrM_blkAt_glEmb__2754a1f94ad3
