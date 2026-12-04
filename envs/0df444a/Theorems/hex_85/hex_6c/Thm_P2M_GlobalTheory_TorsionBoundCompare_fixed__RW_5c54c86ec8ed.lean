-- Prove2me | Theorems.hex_85.hex_6c.Thm_P2M_GlobalTheory_TorsionBoundCompare_fixed__RW_5c54c86ec8ed
-- name    : P2M_GlobalTheory_TorsionBoundCompare_fixed__RW_5c54c86ec8ed
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:23:13.108769+00:00
-- url     : https://prove2.me/theorems/856caaa1-bca8-4c6d-8ef4-f592a46137c3
-- title:
--   P2 M Global Theory Torsion Bound Compare fixed  RW 5c54c86ec8ed: P2 M Global Theory Torsion Bound Compare fixed  RW 5c54c86ec8ed
-- statement:
--   The P2 M Global Theory Torsion Bound Compare fixed  RW 5c54c86ec8ed construction uses the P2 M Global Theory Torsion Bound Compare fixed  RW 5c54c86ec8ed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InclWFrobIter.lean#L210-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InclWFrobIter.lean#L210-L222

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionBoundCompare
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct
open GlobalTheory.IndefiniteRowSideFullHecke.SelmerFiniteUnramified
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_TorsionBoundCompare_fixed__RW_5c54c86ec8ed (LL : FinExt l) (x : RW LL) (hx : φRW LL x = x) :
    ∃ c : ↥(OL LL), x = algebraMap ↥(OL LL) (RW LL) c := by sorry

alias «GlobalTheory».«TorsionBoundCompare».«fixed_φRW» := P2M_GlobalTheory_TorsionBoundCompare_fixed__RW_5c54c86ec8ed
