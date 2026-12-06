-- Prove2me | Theorems.hex_d6.hex_12.Thm_GlobalTheory_IntTerm_gpt_eq
-- name    : GlobalTheory.IntTerm.gpt_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:07:47.349242+00:00
-- url     : https://prove2.me/theorems/d612ad0f-8bd4-5305-b5d0-02f0e1fd6f60
-- title:
--   Int Term: gpt eq
-- statement:
--   The Int Term construction uses the gpt eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/AlgebraMapGFEqGval.lean#L150-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/AlgebraMapGFEqGval.lean#L150-L154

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

theorem GlobalTheory.IntTerm.gpt_eq (T T' : ℕ) (w : Formalism.MainNotions.S.Point D.host.E (D.R.rS + 1)) :
    Formalism.MainNotions.S.LocalSplitGroups.Gpt T T' w = Gq (starRingEnd D.host.E) (T : D.host.E) (T' : D.host.E) (ptMat w) := by sorry
