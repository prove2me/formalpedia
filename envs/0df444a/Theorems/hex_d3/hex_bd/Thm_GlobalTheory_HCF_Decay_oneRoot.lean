-- Prove2me | Theorems.hex_d3.hex_bd.Thm_GlobalTheory_HCF_Decay_oneRoot
-- name    : GlobalTheory.HCF.Decay.oneRoot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:05:25.689377+00:00
-- url     : https://prove2.me/theorems/d3bd4f71-bac2-574c-b4e3-1aa488b7ece3
-- title:
--   Decay: one Root
-- statement:
--   The Decay construction uses the one Root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalRapidDecayOneSimpleRoot.lean#L150-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalRapidDecayOneSimpleRoot.lean#L150-L258

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_7c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjFiniteUnipotentMemOpenSubgroupStatement
import Definitions.hex_9a.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalNormLeOfAlternatingSumScaledUnipFDStatement
import Definitions.hex_43.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReproducingIdentityExtendsHarishChandraSpanStatement
import Definitions.hex_f6.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitOneAddOfSqStatement
import Definitions.hex_e7.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormToLMapPInfLeStatement
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLeOfIsCompactStatement
import Definitions.hex_4c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalRapidDecayOneSimpleRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology GroundTheory.Automorphic.Reduction
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.HCF GlobalTheory.HCF.Decay

theorem GlobalTheory.HCF.Decay.oneRoot (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (L : Subgroup (GL (Fin a) (Af E)))
    (hL : IsOpen (L : Set (GL (Fin a) (Af E)))) (W : Submodule ℂ (Kinf E a → ℂ)) (X : Set (Module.End ℂ (Sm E a) → ℂ))
    (N : ℕ) (β : Lie E a → ℂ) (hβ : ContDiff ℝ ∞ β) (hβc : HasCompactSupport β) (hβu : tsupport β ⊆ invSet E a)
    (hrep : ∀ φ ∈ formsGL E a L W X N, ∀ g : GA E a, ∫ x, chart φ.1 g x * β x = φ.1 g)
    (φ : Sm E a) (hφ : φ ∈ Submodule.span ℂ (formsGL E a L W X N)) (hcusp : IsCuspidal φ.1)
    (Ω : Set (GA E a)) (hΩ : IsCompact Ω) (hΩB : Ω ⊆ ((adelicBorel : Subgroup (GA E a)) : Set (GA E a)))
    (t C₀ : ℝ) (N₀ : ℕ) (ht : 0 < t)
    (hgrow : ∀ b ∈ Ω, ∀ (r : Fin a → ℝ) (hr : ∀ i, 0 < r i), ∀ k ∈ (maxCompact : Subgroup (GA E a)),
      ∀ y : GL (Fin a) (Cinf E), ‖φ.1 (b * diagUnits a (fun i => posIdele (K := E) (r i) (hr i)) * k * infGL E a y)‖ ≤
        C₀ * (∑ i, (r i + (r i)⁻¹)) ^ N₀ * GlobalTheory.CuspRep.height y ^ N₀)
    (m s : ℕ) (hs : 0 < s) (hsa : s < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ Ω, ∀ (r : Fin a → ℝ) (hr : ∀ i, 0 < r i), (∀ i j : Fin a, (j : ℕ) = i + 1 → t * r j ≤ r i) →
      ∀ k ∈ (maxCompact : Subgroup (GA E a)),
      ‖φ.1 (b * diagUnits a (fun i => posIdele (K := E) (r i) (hr i)) * k)‖ ≤
        C * (r ⟨s, hsa⟩ / r ⟨s - 1, by omega⟩) ^ m * (∑ i, (r i + (r i)⁻¹)) ^ N₀ := by sorry
