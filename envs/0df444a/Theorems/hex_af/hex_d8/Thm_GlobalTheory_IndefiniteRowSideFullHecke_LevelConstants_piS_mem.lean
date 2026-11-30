-- Prove2me | Theorems.hex_af.hex_d8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelConstants_piS_mem
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.LevelConstants.piS_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:08:49.696493+00:00
-- url     : https://prove2.me/theorems/afd83a52-f1a8-598f-b219-57f05726a47d
-- title:
--   Level Constants: pi S mem
-- statement:
--   The Level Constants construction uses the pi S mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/WeakIdealLattices.lean#L193-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/WeakIdealLattices.lean#L193-L195

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_d0.hex_e7.Def_Formalism_WeaklyAdmissibleFiltrations_StatementTor
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_cf.hex_74.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_WeakIdealLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LevelConstants
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.IndefiniteRowSideFullHecke.LevelConstants.piS_mem {P : LocPrime l} (AI : LocAinf l P) (K : FinExt l) (s : ℕ) :
    piS AI s ∈ ringAs AI K s := by sorry
