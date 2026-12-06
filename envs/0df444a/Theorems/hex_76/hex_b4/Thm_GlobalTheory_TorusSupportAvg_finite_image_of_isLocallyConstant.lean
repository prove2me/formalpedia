-- Prove2me | Theorems.hex_76.hex_b4.Thm_GlobalTheory_TorusSupportAvg_finite_image_of_isLocallyConstant
-- name    : GlobalTheory.TorusSupportAvg.finite_image_of_isLocallyConstant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:53:55.017402+00:00
-- url     : https://prove2.me/theorems/76b4ee2e-491e-5905-8363-58c32a674fef
-- title:
--   Torus Support Avg: finite image of is Locally Constant
-- statement:
--   The Torus Support Avg construction uses the finite image of is Locally Constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankDeficientSchwartzAverage.lean#L77-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankDeficientSchwartzAverage.lean#L77-L81

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_24.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergPreservesSchwartzB
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankDeficientSchwartzAverage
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

theorem GlobalTheory.TorusSupportAvg.finite_image_of_isLocallyConstant {Ω : Type} [TopologicalSpace Ω] {g : Ω → ℂ} (hg : IsLocallyConstant g)
    {S : Set Ω} (hS : IsCompact S) : (g '' S).Finite := by sorry
