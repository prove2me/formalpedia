-- Prove2me | Theorems.hex_57.hex_7d.Thm_GlobalTheory_FullRankCoinv_LeftScale_factor_eq
-- name    : GlobalTheory.FullRankCoinv.LeftScale.factor_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:04:11.793324+00:00
-- url     : https://prove2.me/theorems/577d1c0f-bcc7-4614-b17a-22582ed9c234
-- title:
--   Left Scale: factor eq
-- statement:
--   The Left Scale construction uses the factor eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiInvariantFunctionalDetPower.lean#L27-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiInvariantFunctionalDetPower.lean#L27-L54

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_9a.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqMulMatIntOrbO
import Definitions.hex_5d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiInvariantFunctionalDetPower
import Theorems.hex_7e.hex_d5.Thm_Formalism_LogVandermondeBounds_StandardLattice_factor_eq
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_b0.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_factor_eq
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
open GlobalTheory GlobalTheory.FullRankCoinv GlobalTheory.FullRankCoinv.LeftScale
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.FullRankCoinv.LeftScale.factor_eq [MeasurableSpace k] [BorelSpace k] (ν : Measure k) [ν.IsAddHaarMeasure] {n d : ℕ}
    (hO : IsClopen (orbO k n d)) (hc : IsCompact (orbO k n d)) (hr : ∀ Y ∈ orbO k n d, Y.rank = n)
    (Λ : (Matrix (Fin n) (Fin d) k → ℂ) →ₗ[ℂ] ℂ) {C : ℂ} (hC0 : C ≠ 0)
    (hC : ∀ φ ∈ fullRk k n d, (∀ Y, φ Y ≠ 0 → Y ∈ orbO k n d) → Λ φ = C * matInt ν φ)
    (h : GL (Fin d) k) (hY : ∃ Y ∈ orbO k n d, Y * h.val ∈ orbO k n d) {m : ℂ}
    (hm : ∀ φ ∈ fullRk k n d, m * Λ (fun Y => φ (Y * h.val)) = Λ φ) :
    m = ((nabs k (gdet h) ^ n : ℝ) : ℂ) := by sorry
