-- Prove2me | Theorems.hex_bb.hex_f6.Thm_GlobalTheory_SumRowType_det_sumE
-- name    : GlobalTheory.SumRowType.det_sumE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T13:01:55.009303+00:00
-- url     : https://prove2.me/theorems/bbf6ae37-38f6-5fcf-b35c-e87641547888
-- title:
--   Sum Row Type: det sum E
-- statement:
--   The Sum Row Type construction uses the det sum E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RowTypeCharacterBlockSumOneEq.lean#L38-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RowTypeCharacterBlockSumOneEq.lean#L38-L67

import Mathlib
import Definitions.hex_a0.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_XiAtPenultimateEqXiCpl1
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_cc.hex_08.Def_Formalism_LocalToGlobal_Columns_ChainTwTopQ
import Definitions.hex_b3.hex_c7.Def_Formalism_LocalToGlobal_Columns_DiagUnitMemAndNormalizesKOne
import Definitions.hex_b9.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiTopTargetTwist
import Definitions.hex_a3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowTypeCharacterBlockSumOneEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2 GlobalTheory.TopStep
open GlobalTheory GlobalTheory.SumRowType
open Matrix

theorem GlobalTheory.SumRowType.det_sumE {E : Type} [Field E] {n : ℕ} (r : ℕ) (hr : r ≤ n) (j : Sp E n ≃ₗ[E] Sp E n) :
    (Matrix.of fun s t : Fin (n + 1 - r) =>
        Loc.atN ((sumE (rfl : n + 1 = n + 1) j 1).toLinearMap (Loc.eN E (n + 1) (r + t.1))) (r + s.1)).det =
      (Matrix.of fun s t : Fin (n - r) => Loc.atN (j.toLinearMap (Loc.eN E n (r + t.1))) (r + s.1)).det := by sorry
