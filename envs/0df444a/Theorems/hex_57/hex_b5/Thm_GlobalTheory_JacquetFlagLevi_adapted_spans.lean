-- Prove2me | Theorems.hex_57.hex_b5.Thm_GlobalTheory_JacquetFlagLevi_adapted_spans
-- name    : GlobalTheory.JacquetFlagLevi.adapted_spans
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:09:34.523318+00:00
-- url     : https://prove2.me/theorems/57b53b10-b09f-5a42-b869-eebf32ae9891
-- title:
--   Jacquet Flag Levi: adapted spans
-- statement:
--   The Jacquet Flag Levi construction uses the adapted spans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransportPositionTwo.lean#L53-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransportPositionTwo.lean#L53-L70

import Mathlib
import Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
import Definitions.hex_34.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviActionLocalGoodPlace
import Definitions.hex_32.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalThetaGoodPlaceLattice
import Definitions.hex_b7.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviIsoPlaneUnique
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_8d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportPositionTwo
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.JacquetFlagLevi
open GlobalTheory.JacquetLevi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n n₁ : ℕ} {Y : Spc F E n} {Y₁ : Spc F E n₁} {H : Plane E n n₁}

theorem GlobalTheory.JacquetFlagLevi.adapted_spans (B : Base F E) {i₀ i₁ : ℕ} (hA : H.IsAdapted σ B Y Y₁ i₀ i₁)
    (hL : Submodule.span E (Y.L : Set (Fin n → E)) = ⊤) (z : Fin n → E) :
    ∃ (s r : E) (u : Fin n₁ → E), z = s • H.x + H.ι *ᵥ u + r • H.y := by sorry
