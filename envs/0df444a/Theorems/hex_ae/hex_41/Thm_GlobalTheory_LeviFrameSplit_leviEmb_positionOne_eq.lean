-- Prove2me | Theorems.hex_ae.hex_41.Thm_GlobalTheory_LeviFrameSplit_leviEmb_positionOne_eq
-- name    : GlobalTheory.LeviFrameSplit.leviEmb_positionOne_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:14:00.159548+00:00
-- url     : https://prove2.me/theorems/ae41cadc-41c2-5a93-8967-66b57768895e
-- title:
--   Levi Frame Split: levi Emb position One eq
-- statement:
--   The Levi Frame Split construction uses the levi Emb position One eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedFrameLocalTorusAction.lean#L16-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedFrameLocalTorusAction.lean#L16-L50

import Mathlib
import Definitions.hex_15.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocIdeleEqIdl
import Definitions.hex_2d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplMapSplitProj
import Definitions.hex_a2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameLocalTorusAction
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.CuspBlock GlobalTheory.JacLineSplit
open GlobalTheory.LineFrame
noncomputable section
open GlobalTheory GlobalTheory.LeviFrameSplit

theorem GlobalTheory.LeviFrameSplit.leviEmb_positionOne_eq (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {d : ℕ} (h2 : 2 ≤ d) (y : kˣ) :
    ((leviEmb k (linePlace h2) (firstBlockScalar k d y) : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) =
      Matrix.diagonal fun j : Fin d => if (j : ℕ) = 0 then (y : k) else 1 := by sorry
