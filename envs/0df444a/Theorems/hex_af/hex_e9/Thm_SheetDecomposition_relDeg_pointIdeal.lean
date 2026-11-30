-- Prove2me | Theorems.hex_af.hex_e9.Thm_SheetDecomposition_relDeg_pointIdeal
-- name    : SheetDecomposition.relDeg_pointIdeal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:34:10.779977+00:00
-- url     : https://prove2.me/theorems/afe912df-6ac4-5445-8b59-dafd40d495fb
-- title:
--   Sheet Decomposition: rel Deg point Ideal
-- statement:
--   The Sheet Decomposition construction uses the rel Deg point Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushPullB.lean#L159-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushPullB.lean#L159-L208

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

theorem SheetDecomposition.relDeg_pointIdeal [Fintype K] [DecidableEq K] [Fintype K'] [DecidableEq K'] (j : K ↪ K') (y : (Σ b, ι' b) → Ω)
    (hy : ∀ b, ∃ i, y ⟨b, i⟩ ≠ 0) [(pointIdeal k y).IsPrime] :
    relDeg j (pointIdeal k y) = IntermediateField.relfinrank (fnField k (y ∘ blockIncl j ι')) (fnField k y) := by sorry
