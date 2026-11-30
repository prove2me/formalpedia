-- Prove2me | Theorems.hex_6e.hex_3a.Thm_GlobalTheory_CompanionTheory_FineProd_ProdDrop_mem_parab_drop
-- name    : GlobalTheory.CompanionTheory.FineProd.ProdDrop.mem_parab_drop
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:42:54.373215+00:00
-- url     : https://prove2.me/theorems/6e3aaa5e-0f0a-5dd4-a7d8-6b747f210db3
-- title:
--   Prod Drop: mem parab drop
-- statement:
--   The Prod Drop construction uses the mem parab drop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InducedProductDropZeroFactors.lean#L22-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InducedProductDropZeroFactors.lean#L22-L34

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_7d.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DropHom
import Definitions.hex_f6.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardBlocksReindexStrictMono
import Definitions.hex_d4.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorProductDropZeroFactors
import Definitions.hex_b7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityJacquetEqBorelJacquetOfS
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_32.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedProductDropZeroFactors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FineProd GlobalTheory.CompanionTheory.FineProd.ProdDrop
variable (k : Type) [Field k] {r r' N : ℕ} (d : Fin r → ℕ) (hd : ∑ a, d a = N) (o : Fin r' → Fin r)
  (ho : StrictMono o) (hz : ∀ j, d j ≠ 0 → j ∈ Set.range o) (hd' : ∑ a, d (o a) = N)
include ho hz

theorem GlobalTheory.CompanionTheory.FineProd.ProdDrop.mem_parab_drop (g : GL (Fin N) k) :
    g ∈ parab k (stdBlocks d hd) ↔ g ∈ parab k (stdBlocks (fun a => d (o a)) hd') := by sorry
