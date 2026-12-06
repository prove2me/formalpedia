-- Prove2me | Theorems.hex_a6.hex_6e.Thm_GlobalTheory_MidJacTransport_glEquiv_mem_unipRad
-- name    : GlobalTheory.MidJacTransport.glEquiv_mem_unipRad
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:34:17.395407+00:00
-- url     : https://prove2.me/theorems/a66e818e-fd3d-594f-a651-eb223d5a8fa2
-- title:
--   Mid Jac Transport: gl Equiv mem unip Rad
-- statement:
--   The Mid Jac Transport construction uses the gl Equiv mem unip Rad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetFieldIsoTransport.lean#L52-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetFieldIsoTransport.lean#L52-L62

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
variable {α : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)]
  [∀ a, DecidableEq (m a)] {N : ℕ}

theorem GlobalTheory.MidJacTransport.glEquiv_mem_unipRad (ψ : K ≃+* L) (e : (Σ a, m a) ≃ Fin N) (g : GL (Fin N) K) :
    GlobalTheory.LFun.SplitTie.glEquiv N ψ g ∈ unipRad L e ↔ g ∈ unipRad K e := by sorry
