-- Prove2me | Theorems.hex_d6.hex_a6.Thm_GlobalTheory_TateTopCompare_tateLocalDualityGood_iff_forall_coreClause
-- name    : GlobalTheory.TateTopCompare.tateLocalDualityGood_iff_forall_coreClause
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:33:31.641465+00:00
-- url     : https://prove2.me/theorems/d6a6cac4-ba34-45dd-a35f-489e93806cb3
-- title:
--   Tate Top Compare: tate Local Duality Good iff forall core Clause
-- statement:
--   The Tate Top Compare construction uses the tate Local Duality Good iff forall core Clause property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TateH2IffAllFiniteExtensions.lean#L334-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TateH2IffAllFiniteExtensions.lean#L334-L338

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

theorem GlobalTheory.TateTopCompare.tateLocalDualityGood_iff_forall_coreClause (D : D7) : TateLocalDualityDegreeTwoGood D ↔
    ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l), Good K s LL →
      CoreClause (D.loc l) K LL := by sorry
