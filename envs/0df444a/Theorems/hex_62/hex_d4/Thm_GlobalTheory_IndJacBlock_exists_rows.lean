-- Prove2me | Theorems.hex_62.hex_d4.Thm_GlobalTheory_IndJacBlock_exists_rows
-- name    : GlobalTheory.IndJacBlock.exists_rows
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:44:50.880748+00:00
-- url     : https://prove2.me/theorems/62d4eda4-2ce8-5f39-b68e-61835156442f
-- title:
--   Ind Jac Block: exists rows
-- statement:
--   The Ind Jac Block construction uses the exists rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetPairInducedFiltration.lean#L136-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetPairInducedFiltration.lean#L136-L178

import Mathlib
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusThreeBlockApply
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_37.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeMatrixCharacterLeviBlockExists
import Definitions.hex_4f.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_LeviEmbMemNormalizerLower
import Definitions.hex_c3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetPairInducedFiltration
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.IndJacBlock GlobalTheory.LeviBlockExponentLocal
open GlobalTheory GlobalTheory.IndJacBlock
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.IndJacBlock.exists_rows (d : ℕ) (b : Fin 2 → ℕ) :
    ∃ (r : SizeMatrix (fun j : Fin 2 => Fin (b j)) (fun j : Fin 3 => Fin (sz3 d j)) → Fin 2)
      (r' : SizeMatrix (fun j : Fin 2 => Fin (b j)) (fun j : Fin 3 => Fin (sz3 d j)) → Fin 2),
      (∀ bm : SizeMatrix (fun j : Fin 2 => Fin (b j)) (fun j : Fin 3 => Fin (sz3 d j)), bm.1 (r bm) 0 = 1) ∧
      (∀ bm : SizeMatrix (fun j : Fin 2 => Fin (b j)) (fun j : Fin 3 => Fin (sz3 d j)), bm.1 (r' bm) 2 = 1) ∧
      ∀ s t, r s = r t → r' s = r' t → s = t := by sorry
