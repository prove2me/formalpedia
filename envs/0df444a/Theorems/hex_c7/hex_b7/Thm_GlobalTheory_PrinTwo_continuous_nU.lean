-- Prove2me | Theorems.hex_c7.hex_b7.Thm_GlobalTheory_PrinTwo_continuous_nU
-- name    : GlobalTheory.PrinTwo.continuous_nU
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:55:40.551306+00:00
-- url     : https://prove2.me/theorems/c7b7da86-3c35-5a2b-9218-c8f942b9670c
-- title:
--   Prin Two: continuous n U
-- statement:
--   The Prin Two construction uses the continuous n U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalSeriesCoordinateLocallyConstant.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalSeriesCoordinateLocallyConstant.lean#L24-L30

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_10.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSeriesCoordinateLocallyConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix Topology
open GlobalTheory GlobalTheory.PrinTwo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.PrinTwo.continuous_nU : Continuous (nU : k → GL (Fin (1 + 1)) k) := by sorry
