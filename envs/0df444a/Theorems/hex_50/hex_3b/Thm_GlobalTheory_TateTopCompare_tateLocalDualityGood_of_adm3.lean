-- Prove2me | Theorems.hex_50.hex_3b.Thm_GlobalTheory_TateTopCompare_tateLocalDualityGood_of_adm3
-- name    : GlobalTheory.TateTopCompare.tateLocalDualityGood_of_adm3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:34:54.666029+00:00
-- url     : https://prove2.me/theorems/503b7772-54ff-570b-b2f7-f038cadc9483
-- title:
--   Tate Top Compare: tate Local Duality Good of adm3
-- statement:
--   The Tate Top Compare construction uses the tate Local Duality Good of adm3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TateH2IffAllFiniteExtensions.lean#L340-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TateH2IffAllFiniteExtensions.lean#L340-L341

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_c9.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TateLocalDualityTopDegree
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_2f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateH2IffAllFiniteExtensions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TateTopCompare
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.TateLocalDualityDegreeTwo

theorem GlobalTheory.TateTopCompare.tateLocalDualityGood_of_adm3 {D : D7} (h : Formalism.MainNotions.LocalSituation.adm3 D) : TateLocalDualityDegreeTwoGood D := by sorry
