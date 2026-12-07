-- Prove2me | Theorems.hex_9f.hex_f6.Thm_P2M_GlobalTheory_IntTerm_RecTerm_coMat_fl__d24fc474cd62
-- name    : P2M_GlobalTheory_IntTerm_RecTerm_coMat_fl__d24fc474cd62
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:58:57.980133+00:00
-- url     : https://prove2.me/theorems/9ff65742-f623-5f48-a1cc-7e18d935693d
-- title:
--   P2 M Global Theory Int Term Rec Term co Mat fl  d24fc474cd62: P2 M Global Theory Int Term Rec Term co Mat fl  d24fc474cd62
-- statement:
--   The P2 M Global Theory Int Term Rec Term co Mat fl  d24fc474cd62 construction uses the P2 M Global Theory Int Term Rec Term co Mat fl  d24fc474cd62 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/AlgebraMapGFEqGval.lean#L108-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/AlgebraMapGFEqGval.lean#L108-L108

import Mathlib
import Definitions.hex_78.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoordinatesFlagVector
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfSignature
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_f2.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AlgebraMapGFEqGval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IntPair Formalism.BasicNotions
open Formalism.MainNotions.S (FlagG ZhatOM IsInCell ptMat)
open Formalism.MainNotions.S.Lat (LFlag hS Tu gS)
open GlobalTheory GlobalTheory.IntTerm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u u' : D.what₂.Word}
open GlobalTheory.IntTerm.RecTerm
variable (t : RecTerm D u u')

theorem P2M_GlobalTheory_IntTerm_RecTerm_coMat_fl__d24fc474cd62 : coMat (hS D) (Formalism.MainNotions.S.Lat.frame t.fl') = t.fr := by sorry

alias «GlobalTheory».«IntTerm».«RecTerm».«coMat_fl'» := P2M_GlobalTheory_IntTerm_RecTerm_coMat_fl__d24fc474cd62
