-- Prove2me | Theorems.hex_97.hex_fe.Thm_GlobalTheory_MidJacTwist_modExp_mid
-- name    : GlobalTheory.MidJacTwist.modExp_mid
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:02:16.845241+00:00
-- url     : https://prove2.me/theorems/97fea173-7095-5b90-a90d-4b108ad49061
-- title:
--   Mid Jac Twist: mod Exp mid
-- statement:
--   The Mid Jac Twist construction uses the mod Exp mid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetDetInducedTwist.lean#L67-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetDetInducedTwist.lean#L67-L68

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripSizesSum
import Definitions.hex_11.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankSB
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_53.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetDetInducedTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThK.MidJac GlobalTheory.CuspBlock GlobalTheory.LocGL
open GlobalTheory GlobalTheory.MidJacTwist
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.MidJacTwist.modExp_mid (l n c : ℕ) : modExp (fun j : Fin 3 => Fin ((![l, n, c] : Fin 3 → ℕ) j)) 1 = (c : ℤ) - l := by sorry
