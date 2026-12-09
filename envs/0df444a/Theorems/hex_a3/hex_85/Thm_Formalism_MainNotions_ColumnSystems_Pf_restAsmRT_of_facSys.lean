-- Prove2me | Theorems.hex_a3.hex_85.Thm_Formalism_MainNotions_ColumnSystems_Pf_restAsmRT_of_facSys
-- name    : Formalism.MainNotions.ColumnSystems.Pf.restAsmRT_of_facSys
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T05:44:53.727979+00:00
-- url     : https://prove2.me/theorems/a385781d-c034-5fc7-90c8-9c72b795df77
-- title:
--   Pf: rest Asm RT of fac Sys
-- statement:
--   The Pf construction uses the rest Asm RT of fac Sys property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/LatticeLeSpanPsiImage.lean#L162-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/LatticeLeSpanPsiImage.lean#L162-L172

import Definitions.hex_6c.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColGen
import Definitions.hex_22.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_LatticeLeSpanPsiImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.PolBridge

theorem Formalism.MainNotions.ColumnSystems.Pf.restAsmRT_of_facSys {D : Formalism.BasicNotions.D7} (hA : admitted D) (h : FacSysCondition) : RestAsmRT := by sorry
