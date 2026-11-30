-- Prove2me | Theorems.hex_87.hex_95.Thm_GlobalTheory_RankFibre_fibre_mem_indSpace
-- name    : GlobalTheory.RankFibre.fibre_mem_indSpace
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T19:14:24.212007+00:00
-- url     : https://prove2.me/theorems/8795c17d-6f3b-40f6-b0d1-690d658aff7f
-- title:
--   Rank Fibre: fibre mem ind Space
-- statement:
--   The Rank Fibre construction uses the fibre mem ind Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreMemInducedSpace.lean#L39-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreMemInducedSpace.lean#L39-L91

import Mathlib
import Definitions.hex_11.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankSB
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_b7.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreMemInducedSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GlobalTheory.SplitFlip GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.WeilM
open GlobalTheory GlobalTheory.RankFibre
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
local notation:70 M:70 " ⬝ₘ " N:71 => HMul.hMul (self := Matrix.instHMulOfFintypeOfMulOfAddCommMonoid) M N
variable [MeasurableSpace k] [BorelSpace k]

theorem GlobalTheory.RankFibre.fibre_mem_indSpace (a b : ℕ) (ν β : kˣ →* ℂˣ) (Φ : Matrix (Fin a) (Fin (a + b)) k → ℂ) :
    fibre ν β a b Φ ∈ indSpace (parab k (blocks a b)) (ofChar (parChar ν β a b)) := by sorry
