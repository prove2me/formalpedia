-- Prove2me | Theorems.hex_c5.hex_00.Thm_GlobalTheory_LogResInt_hasHoloImm_of_rank
-- name    : GlobalTheory.LogResInt.hasHoloImm_of_rank
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:53:54.156169+00:00
-- url     : https://prove2.me/theorems/c500db17-3092-4e10-bed6-956feb5d1f0e
-- title:
--   Log Res Int: has Holo Imm of rank
-- statement:
--   The Log Res Int construction uses the has Holo Imm of rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasHoloImmOfFiniteClosedCover.lean#L64-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasHoloImmOfFiniteClosedCover.lean#L64-L150

import Mathlib
import Definitions.hex_fe.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedOfIsAnalyticSubset
import Definitions.hex_6d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasHoloImmOfFiniteClosedCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogResInt
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions
noncomputable section

theorem GlobalTheory.LogResInt.hasHoloImm_of_rank {d n' : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : FinHolAtlas d X) (B : FinHolAtlas (n' + 1) Y) (μ : Y → X) (hμ : HoloMap B A μ)
    (V : Set Y) (T : Set X) (hVT : ∀ w' ∈ V, μ w' ∈ T) (w : Y)
    (χ : OpenPartialHomeomorph Y (Fin (n' + 1) → ℂ)) (a : Fin (n' + 1)) (hχ : IsCompatChart B χ)
    (hw : w ∈ V) (hwχ : w ∈ χ.source) (hV : V ∩ χ.source = {w' ∈ χ.source | χ w' a = 0})
    (hrank : n' ≤ Module.finrank ℂ (LinearMap.range
      (((fderiv ℂ (fun z => A.chart (chartIdx A (μ w)) (μ (χ.symm z))) (χ w) :
          (Fin (n' + 1) → ℂ) →L[ℂ] (Fin d → ℂ)) : (Fin (n' + 1) → ℂ) →ₗ[ℂ] (Fin d → ℂ)).comp
        (LinearMap.ker (LinearMap.proj a : (Fin (n' + 1) → ℂ) →ₗ[ℂ] ℂ)).subtype))) :
    HasHoloImm A T n' := by sorry
