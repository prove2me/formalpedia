-- Prove2me | Theorems.hex_6b.hex_4b.Thm_P2M_GlobalTheory_TameIwahori_PermCell_emb__one_mem_KO_7986e8e71a08
-- name    : P2M_GlobalTheory_TameIwahori_PermCell_emb__one_mem_KO_7986e8e71a08
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:14:39.016546+00:00
-- url     : https://prove2.me/theorems/6b4b7efb-a1c8-5015-811f-26b07c4404b4
-- title:
--   P2 M Global Theory Tame Iwahori Perm Cell emb  one mem KO 7986e8e71a08: P2 M Global Theory Tame Iwahori Perm Cell emb  one mem KO 7986e8e71a08
-- statement:
--   The P2 M Global Theory Tame Iwahori Perm Cell emb  one mem KO 7986e8e71a08 construction uses the P2 M Global Theory Tame Iwahori Perm Cell emb  one mem KO 7986e8e71a08 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TameIwahoriVectorTwoBlockProductPermValueFirst.lean#L45-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TameIwahoriVectorTwoBlockProductPermValueFirst.lean#L45-L65

import Mathlib
import Definitions.hex_9b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIwVecTrivial
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_25.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyInv
import Definitions.hex_03.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameIwahoriVectorTwoBlockProductPermValueFirst
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.ThetaGL GlobalTheory.TameIwahori ValuativeRel Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.TameIwahori GlobalTheory.TameIwahori.PermCell
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_TameIwahori_PermCell_emb__one_mem_KO_7986e8e71a08 {r t : ℕ} {m : GL (Fin r) k} (hm : m ∈ KO k (Fin r)) :
    emb₂ k (stdSum (rfl : r + t = r + t)) (m, 1) ∈ KO k (Fin (r + t)) := by sorry

alias «GlobalTheory».«TameIwahori».«PermCell».«emb₂_one_mem_KO» := P2M_GlobalTheory_TameIwahori_PermCell_emb__one_mem_KO_7986e8e71a08
