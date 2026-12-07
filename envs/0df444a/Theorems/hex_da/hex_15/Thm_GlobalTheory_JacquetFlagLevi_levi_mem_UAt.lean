-- Prove2me | Theorems.hex_da.hex_15.Thm_GlobalTheory_JacquetFlagLevi_levi_mem_UAt
-- name    : GlobalTheory.JacquetFlagLevi.levi_mem_UAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:06:38.997644+00:00
-- url     : https://prove2.me/theorems/da1503d1-71e4-5b46-8a40-a9cde4fdf537
-- title:
--   Jacquet Flag Levi: levi mem UAt
-- statement:
--   The Jacquet Flag Levi construction uses the levi mem UAt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransportPositionTwo.lean#L24-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransportPositionTwo.lean#L24-L51

import Mathlib
import Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
import Definitions.hex_34.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviActionLocalGoodPlace
import Definitions.hex_32.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalThetaGoodPlaceLattice
import Definitions.hex_b7.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviIsoPlaneUnique
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_8d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportPositionTwo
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

theorem GlobalTheory.JacquetFlagLevi.levi_mem_UAt (hspan : ∀ z : Fin n → E, ∃ (s r : E) (u : Fin n₁ → E), z = s • H.x + H.ι *ᵥ u + r • H.y)
    {v : Pl F} {t : (AE F E)ˣ} {h₁ : UA σ Y₁.J} {m : UA σ Y.J} (hL : IsLevi (W₁ := Y₁) H t h₁ m)
    (ht : ∀ c : AF F, evFin F v c = 0 → c • ((t : AE F E) - 1) = 0)
    (ht' : ∀ c : AF F, evFin F v c = 0 → c • (((t⁻¹ : (AE F E)ˣ) : AE F E) - 1) = 0)
    (hh : h₁ ∈ UAt σ Y₁ (evFin F v)) : m ∈ UAt σ Y (evFin F v) := by sorry
