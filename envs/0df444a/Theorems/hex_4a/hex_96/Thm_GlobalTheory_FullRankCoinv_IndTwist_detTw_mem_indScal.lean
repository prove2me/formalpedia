-- Prove2me | Theorems.hex_4a.hex_96.Thm_GlobalTheory_FullRankCoinv_IndTwist_detTw_mem_indScal
-- name    : GlobalTheory.FullRankCoinv.IndTwist.detTw_mem_indScal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:38:55.590082+00:00
-- url     : https://prove2.me/theorems/4a9666cd-dd09-54d6-a4e2-7dca8b822872
-- title:
--   Ind Twist: det Tw mem ind Scal
-- statement:
--   The Ind Twist construction uses the det Tw mem ind Scal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedFullRankIrreducible.lean#L109-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedFullRankIrreducible.lean#L109-L126

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedScalarIrreducible
import Definitions.hex_d8.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedFullRankIrreducible
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem GlobalTheory.FullRankCoinv.IndTwist.detTw_mem_indScal {a n : ℕ} (ν : kˣ →* ℂˣ) {f : GL (Fin (a + n)) k → ℂ} (hf : f ∈ indSp k n (a + n) ν) :
    detTw (a + n) ((n : ℂ) / 2) f ∈ GlobalTheory.RankFibre.indScal ν ν⁻¹ a n := by sorry
