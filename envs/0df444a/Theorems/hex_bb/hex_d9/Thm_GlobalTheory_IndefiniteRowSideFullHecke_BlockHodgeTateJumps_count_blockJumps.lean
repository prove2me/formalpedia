-- Prove2me | Theorems.hex_bb.hex_d9.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockHodgeTateJumps_count_blockJumps
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.BlockHodgeTateJumps.count_blockJumps
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:06:10.690077+00:00
-- url     : https://prove2.me/theorems/bbd99de0-38d7-5889-b12b-76fea2b14c5c
-- title:
--   Block Hodge Tate Jumps: count block Jumps
-- statement:
--   The Block Hodge Tate Jumps construction uses the count block Jumps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/BlockHodgeTateJumps.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/BlockHodgeTateJumps.lean#L31-L34

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_35.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockHodgeTateJumps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BlockHodgeTateJumps

theorem GlobalTheory.IndefiniteRowSideFullHecke.BlockHodgeTateJumps.count_blockJumps (t : ℕ) (a : ℤ) :
    (blockJumps t).count a = if 0 ≤ a ∧ a < (t : ℤ) then 1 else 0 := by sorry
