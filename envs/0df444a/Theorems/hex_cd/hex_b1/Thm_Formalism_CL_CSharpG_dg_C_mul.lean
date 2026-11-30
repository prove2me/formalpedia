-- Prove2me | Theorems.hex_cd.hex_b1.Thm_Formalism_CL_CSharpG_dg_C_mul
-- name    : Formalism.CL.CSharpG.dg_C_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T18:36:29.702422+00:00
-- url     : https://prove2.me/theorems/cdb15caa-ac34-4a6c-a009-b4226298e01f
-- title:
--   CSharp G: dg C mul
-- statement:
--   The CSharp G construction uses the dg C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpG.lean#L97-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpG.lean#L97-L99

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PowerSeries
noncomputable section
open Formalism Formalism.CL
open Formalism.CL.CSharpG
variable {p : ℕ} [hp : Fact p.Prime]

theorem Formalism.CL.CSharpG.dg_C_mul {D : ℕ} {a : ℚ_[p]} {f : PowerSeries ℚ_[p]} (hf : Dg p D f) :
    Dg p D (C a * f) := by sorry
