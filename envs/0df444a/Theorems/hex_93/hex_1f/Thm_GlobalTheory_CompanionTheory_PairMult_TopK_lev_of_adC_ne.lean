-- Prove2me | Theorems.hex_93.hex_1f.Thm_GlobalTheory_CompanionTheory_PairMult_TopK_lev_of_adC_ne
-- name    : GlobalTheory.CompanionTheory.PairMult.TopK.lev_of_adC_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:44:08.053136+00:00
-- url     : https://prove2.me/theorems/931f3afe-c195-59a7-927d-ac7b7159531c
-- title:
--   Top K: lev of ad C ne
-- statement:
--   The Top K construction uses the lev of ad C ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CreqAnnqTopqSame.lean#L104-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CreqAnnqTopqSame.lean#L104-L118

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_c1.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CreqAnnqTopqSame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open scoped InnerProductSpace
open GlobalTheory.CompanionTheory.PairMult
open Formalism.REAL (GlRel KHighest)
open CompanionTheory.D.LK (Pos)
open CompanionTheory.RgExh.U (adC)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.TopK
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.PairMult.TopK.lev_of_adC_ne {lev : Fin n → ℕ} {p q : Fin n} {i k : Pos n} (hpq : lev p = lev q)
    (hi : lev i.1.1 < lev i.1.2) (h : adC p q i k ≠ 0) : lev k.1.1 < lev k.1.2 := by sorry
