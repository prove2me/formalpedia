-- Prove2me | Theorems.hex_86.hex_87.Thm_GlobalTheory_FullRankCoinv_IndTwist_parChar_eq
-- name    : GlobalTheory.FullRankCoinv.IndTwist.parChar_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:38:38.093856+00:00
-- url     : https://prove2.me/theorems/8687142a-7978-58aa-8b36-64522b1fbce3
-- title:
--   Ind Twist: par Char eq
-- statement:
--   The Ind Twist construction uses the par Char eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedFullRankIrreducible.lean#L58-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedFullRankIrreducible.lean#L58-L81

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedScalarIrreducible
import Definitions.hex_d8.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedFullRankIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitFlip
open scoped Matrix
open GlobalTheory GlobalTheory.FullRankCoinv GlobalTheory.FullRankCoinv.IndTwist
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.FullRankCoinv.IndTwist.parChar_eq {a n : ℕ} (ν : kˣ →* ℂˣ) (p : parab k (GlobalTheory.RankFibre.blocks a n)) :
    ((GlobalTheory.RankFibre.parChar ν ν⁻¹ a n p : ℂˣ) : ℂ) =
      apow (gdet (p : GL (Fin (a + n)) k)) ((n : ℂ) / 2) *
        ((((ν (gdet (leviProj k (GlobalTheory.RankFibre.blocks a n) p true)))⁻¹ : ℂˣ) : ℂ) *
          apow (gdet (leviProj k (GlobalTheory.RankFibre.blocks a n) p true)) (-((a + n : ℕ) : ℂ) / 2)) := by sorry
