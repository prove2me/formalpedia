-- Prove2me | Theorems.hex_b0.hex_7f.Thm_GlobalTheory_TorusSupportAvg_rank_ne_of_vecMul_eq_zero
-- name    : GlobalTheory.TorusSupportAvg.rank_ne_of_vecMul_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:53:58.003752+00:00
-- url     : https://prove2.me/theorems/b07fd0a5-e0d2-5398-8d02-c2746a5008e9
-- title:
--   Torus Support Avg: rank ne of vec Mul eq zero
-- statement:
--   The Torus Support Avg construction uses the rank ne of vec Mul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankDeficientSchwartzAverage.lean#L83-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankDeficientSchwartzAverage.lean#L83-L94

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_24.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergPreservesSchwartzB
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankDeficientSchwartzAverage
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
noncomputable section
open GlobalTheory GlobalTheory.TorusSupportAvg

theorem GlobalTheory.TorusSupportAvg.rank_ne_of_vecMul_eq_zero {K : Type} [Field K] {n d : ℕ} {c : Fin n → K} (hc : c ≠ 0)
    {Y : Matrix (Fin n) (Fin d) K} (h : Matrix.vecMul c Y = 0) : Y.rank ≠ n := by sorry
