-- Prove2me | Theorems.hex_b1.hex_82.Thm_GlobalTheory_CompanionTheory_FineProd_JmDrop_dropHom_surjective
-- name    : GlobalTheory.CompanionTheory.FineProd.JmDrop.dropHom_surjective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:54:24.526352+00:00
-- url     : https://prove2.me/theorems/b18246b9-ccdc-5c64-912a-3915e51aa107
-- title:
--   Jm Drop: drop Hom surjective
-- statement:
--   The Jm Drop construction uses the drop Hom surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetMultiplicityDropZeroBlocks.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetMultiplicityDropZeroBlocks.lean#L18-L33

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_7d.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DropHom
import Definitions.hex_27.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardBlocksReindexStrictMonoStatement
import Definitions.hex_e2.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorProductDropZeroFactorsStatement
import Definitions.hex_b7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityJacquetEqBorelJacquetOfS
import Definitions.hex_00.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityDropZeroBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FineProd GlobalTheory.CompanionTheory.FineProd.JmDrop
variable {R : Type} [Field R] {r r' : ℕ} {d : Fin r → ℕ} {o : Fin r' → Fin r}

theorem GlobalTheory.CompanionTheory.FineProd.JmDrop.dropHom_surjective (ho : Function.Injective o) :
    Function.Surjective (GlobalTheory.CompanionTheory.FineProd.dropHom (k := R) d o) := by sorry
