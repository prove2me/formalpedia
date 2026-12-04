-- Prove2me | Theorems.hex_7e.hex_ca.Thm_GlobalTheory_ArchGrid_level_pos
-- name    : GlobalTheory.ArchGrid.level_pos
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:00:26.80981+00:00
-- url     : https://prove2.me/theorems/7eca3d45-5cac-5bde-82eb-12d3234c37b3
-- title:
--   Arch Grid: level pos
-- statement:
--   The Arch Grid construction uses the level pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanBoundBottomPairsNormsGrid.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanBoundBottomPairsNormsGrid.lean#L11-L16

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_aa.hex_37.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsSmallSpherical
import Definitions.hex_f0.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ArchSt
import Definitions.hex_5a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareBottomPairsSmallReferenceTupleStatement
import Definitions.hex_df.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanBoundBottomPairsNormsGrid
import Theorems.hex_d8.hex_d3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TotallyPositiveExponents_level_pos
import Theorems.hex_93.hex_cb.Thm_GlobalTheory_NormSum_Pair_level_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.IndefR Formalism.IndefR.Links IsDedekindDomain NumberField
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.SqTop GlobalTheory.NormSum Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open GlobalTheory GlobalTheory.ArchGrid

theorem GlobalTheory.ArchGrid.level_pos {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ t0 : ℂ} {Q : ℕ} (P : Pair D cc δ t0 Q) : 0 < Q := by sorry
