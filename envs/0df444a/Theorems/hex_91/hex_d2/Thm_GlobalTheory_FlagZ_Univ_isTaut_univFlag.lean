-- Prove2me | Theorems.hex_91.hex_d2.Thm_GlobalTheory_FlagZ_Univ_isTaut_univFlag
-- name    : GlobalTheory.FlagZ.Univ.isTaut_univFlag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:35:59.506865+00:00
-- url     : https://prove2.me/theorems/91d20b3b-1e5b-5cd5-8017-ede9279747b6
-- title:
--   Univ: is Taut univ Flag
-- statement:
--   The Univ construction uses the is Taut univ Flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagVarietyLiftExists.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagVarietyLiftExists.lean#L29-L30

import Mathlib
import Definitions.hex_12.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkStepMono
import Definitions.hex_60.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMulApplyEqZeroOfMinor
import Definitions.hex_4c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellOpenImmersion
import Definitions.hex_3d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPointInSomeCell
import Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqFlagPtOfIsLocalRing
import Definitions.hex_7a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColSec
import Definitions.hex_0c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalFlagUniversalStatement
import Definitions.hex_9c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalSubbundleRankStatement
import Definitions.hex_7c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoInclLastStatement
import Definitions.hex_0a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackFlagSectionsFrame
import Definitions.hex_c7.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyLiftExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.Univ
open GlobalTheory.QCoh (freeModule)
noncomputable section
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.Univ

theorem GlobalTheory.FlagZ.Univ.isTaut_univFlag (ι : Type) [Fintype ι] (N : ℕ) : GlobalTheory.FlagZ.Taut.IsTaut ι N (univFlag ι N) := by sorry
