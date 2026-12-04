-- Prove2me | Theorems.hex_9e.hex_8f.Thm_Formalism_MainNotions_RT_tCV_of_tied
-- name    : Formalism.MainNotions.RT.tCV_of_tied
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:21:51.122069+00:00
-- url     : https://prove2.me/theorems/9e8fd377-4848-5ec4-a21e-2255eacc9a80
-- title:
--   RT: t CV of tied
-- statement:
--   The RT construction uses the t CV of tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/LinkGLOBAL7Tied4.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/LinkGLOBAL7Tied4.lean#L18-L24

import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Definitions.hex_c0.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_Statement
import Definitions.hex_51.hex_38.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColStd
import Definitions.hex_74.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_BothSym
import Definitions.hex_4a.hex_e2.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkGLOBAL7Tied4
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RT
open Formalism.BasicNotions Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory

theorem Formalism.MainNotions.RT.tCV_of_tied {eps : ℝ} (Fm : FamP eps) (hCV : ColumnValuationFromTwistCompatibility) (hT : tCVTies Fm) :
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (i : Fm.Ix x) u, Nonempty (flipTwoThree.ColVal (Fm.D x i) u) := by sorry
