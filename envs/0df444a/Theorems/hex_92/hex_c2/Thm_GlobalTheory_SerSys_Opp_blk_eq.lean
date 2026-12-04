-- Prove2me | Theorems.hex_92.hex_c2.Thm_GlobalTheory_SerSys_Opp_blk_eq
-- name    : GlobalTheory.SerSys.Opp.blk_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:44:51.973903+00:00
-- url     : https://prove2.me/theorems/92c240e4-cf92-5876-bd2e-b49ccc6d477d
-- title:
--   Opp: blk eq
-- statement:
--   The Opp construction uses the blk eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesEqOfOpposite.lean#L35-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesEqOfOpposite.lean#L35-L51

import Mathlib
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemChainVecsDet
import Definitions.hex_81.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntertwinerUnipotentInvariant
import Definitions.hex_96.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesEqOfOpposite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.GLp.Supp GlobalTheory.SerSys GlobalTheory.TypeLeaf Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SerSys GlobalTheory.SerSys.Opp
open GlobalTheory.GLq.Opp
variable {g : ℕ} [Fact g.Prime] {k l n : ℕ}

theorem GlobalTheory.SerSys.Opp.blk_eq (x : Gn g k) (y : Gn g l) : blk k l (k + l) x y = par finSumFinEquiv x 0 y := by sorry
