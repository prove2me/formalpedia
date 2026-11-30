-- Prove2me | Theorems.hex_58.hex_d3.Thm_SheetDecomposition_pointIdeal_comp
-- name    : SheetDecomposition.pointIdeal_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:34:15.781226+00:00
-- url     : https://prove2.me/theorems/58d3e52a-ce91-5dae-bdfd-fa144d33f9af
-- title:
--   Sheet Decomposition: point Ideal comp
-- statement:
--   The Sheet Decomposition construction uses the point Ideal comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushPullB.lean#L45-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushPullB.lean#L45-L64

import Definitions.hex_37.hex_3f.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushDim
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_93.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PDivPushForward
import Definitions.hex_8e.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PContractRelDimLe
import Definitions.hex_a6.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_NumericalSegre
import Definitions.hex_fe.hex_b6.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushPullB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open ReciprocityTheory.ChartRestriction.G MvPolynomial
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR GroundTheory.Heights₂.Heights.FieldNumbers
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] {K : Type} {ι : K → Type} {K' : Type} {ι' : K' → Type}

theorem SheetDecomposition.pointIdeal_comp (y : (Σ b, ι' b) → Ω) (κ : K → K') (hκ : Function.Injective κ) (v : (Σ b, ι b) → Σ b, ι' b)
    (hv : ∀ p, (v p).1 = κ p.1) : pointIdeal k (y ∘ v) = (pointIdeal k y).comap (rename v : MRing ι k →ₐ[k] MRing ι' k) := by sorry
