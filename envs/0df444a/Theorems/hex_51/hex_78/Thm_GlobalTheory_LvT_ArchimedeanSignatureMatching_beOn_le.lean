-- Prove2me | Theorems.hex_51.hex_78.Thm_GlobalTheory_LvT_ArchimedeanSignatureMatching_beOn_le
-- name    : GlobalTheory.LvT.ArchimedeanSignatureMatching.beOn_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:48:16.239389+00:00
-- url     : https://prove2.me/theorems/517860e6-cc10-5c6d-8c8b-60e357c43365
-- title:
--   Archimedean Signature Matching: be On le
-- statement:
--   The Archimedean Signature Matching construction uses the be On le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ExistsBranchingCoordinatesIff.lean#L225-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ExistsBranchingCoordinatesIff.lean#L225-L236

import Mathlib
import Definitions.hex_d2.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelChainSharpColumnValuationOwnChainIff
import Definitions.hex_74.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsBranchingCoordinatesIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
variable {D : D7} {u : D.what₂.Word}
variable {X : Ch D u}

theorem GlobalTheory.LvT.ArchimedeanSignatureMatching.beOn_le {P : Pend X} (h : ArchimedeanSignatureMatching P) (τ : D.what₂.Tau) :
    X.fm.beOn τ ≤ Formalism.MainNotions.PrimeDegreeVariant.brBd (Nm_succ D.R) (lamTr X τ) (sgTr X τ) := by sorry
