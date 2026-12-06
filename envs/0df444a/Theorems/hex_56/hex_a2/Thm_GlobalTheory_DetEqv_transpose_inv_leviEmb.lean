-- Prove2me | Theorems.hex_56.hex_a2.Thm_GlobalTheory_DetEqv_transpose_inv_leviEmb
-- name    : GlobalTheory.DetEqv.transpose_inv_leviEmb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:24:12.221055+00:00
-- url     : https://prove2.me/theorems/56a2f31c-0a7e-55aa-b8a9-9b119305e006
-- title:
--   Det Eqv: transpose inv levi Emb
-- statement:
--   The Det Eqv construction uses the transpose inv levi Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransposeInvLeviEmb.lean#L42-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransposeInvLeviEmb.lean#L42-L60

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_dd.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantVanishingAtZeroStatement
import Definitions.hex_3e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFunctionalLargeRankVanishStatement
import Definitions.hex_db.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilInvariantFunctionalInductionStatement
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitWeilEquivariantFunctionalUniqueStatement
import Definitions.hex_68.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitWeilEquivariantFunctionalBlockStatement
import Definitions.hex_8c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransposeInvLeviEmb
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.SplitWeil
open GlobalTheory GlobalTheory.DetEqv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.DetEqv.transpose_inv_leviEmb (x x' : ℕ) (g : GL (Fin (![x, x'] 1)) k) :
    (((leviEmb k (GlobalTheory.ThK.MidJac.e2 x x') (Pi.mulSingle (1 : Fin 2) (GlobalTheory.SplitFlip.invT g)))⁻¹ :
        GL (Fin (x + x')) k) : Matrix (Fin (x + x')) (Fin (x + x')) k).transpose =
      ((leviEmb k (GlobalTheory.ThK.MidJac.e2 x x') (Pi.mulSingle (1 : Fin 2) g) : GL (Fin (x + x')) k) :
        Matrix (Fin (x + x')) (Fin (x + x')) k) := by sorry
