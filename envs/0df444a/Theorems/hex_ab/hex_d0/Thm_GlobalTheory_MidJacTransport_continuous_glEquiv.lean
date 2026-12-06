-- Prove2me | Theorems.hex_ab.hex_d0.Thm_GlobalTheory_MidJacTransport_continuous_glEquiv
-- name    : GlobalTheory.MidJacTransport.continuous_glEquiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:32:15.969142+00:00
-- url     : https://prove2.me/theorems/abd06be1-9072-5fe4-a7aa-8e6c2acf2e94
-- title:
--   Mid Jac Transport: continuous gl Equiv
-- statement:
--   The Mid Jac Transport construction uses the continuous gl Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetFieldIsoTransport.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetFieldIsoTransport.lean#L41-L47

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripSizesSum
import Definitions.hex_11.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankSB
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_c0.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubquotientTransport
import Definitions.hex_f1.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetFieldIsoTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThK.MidJac GlobalTheory.CuspBlock
noncomputable section
open GlobalTheory GlobalTheory.MidJacTransport
open GlobalTheory.FieldTransportInd GlobalTheory.ThK.DetProd
variable {K L : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

theorem GlobalTheory.MidJacTransport.continuous_glEquiv (ψ : K ≃+* L) (hψ : Continuous ψ) {N : ℕ} :
    Continuous (GlobalTheory.LFun.SplitTie.glEquiv N ψ) := by sorry
